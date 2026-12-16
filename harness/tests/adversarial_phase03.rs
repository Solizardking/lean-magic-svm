//! Blind adversarial suite for phase-03 (`MagicExamples.Vault`, `build/vault.so`).
//!
//! Written only from the plan's phase file and the module doc comment of `MagicExamples/Vault.lean`
//! (instruction table, PDAs, layout, errors). Everything here is built by hand from that
//! documentation: instruction encodings, the 712-byte state decoder, SPL Token account / mint
//! layouts and a pure Rust reference model. Real SPL Token (LiteSVM built-in) and the real
//! delegation program (`fixtures/dlp.so`) run underneath; no token mocks.
//!
//! 1. Seeded randomized stateful runs (std-only RNG) mixing valid and hostile ops on the base layer
//!    and the ER simulation. After every step the decoded state, every tracked token balance and
//!    `vault.amount == Σ balances + donations` are checked against the model, and every rejected
//!    transaction must leave all of its accounts byte-identical.
//! 2. Targeted tests for each adversarial case listed in the phase file.

#![allow(deprecated)] // `InstructionError::NotEnoughAccountKeys` is what the program's error code maps to.

use std::collections::BTreeMap;

use litesvm::LiteSVM;
use magic_svm_test::*;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::error::InstructionError;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction_error::TransactionError;

const VAULT_ID: Address = Address::new_from_array([0x5a; 32]);
const TOKEN_ID: Address = Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const TOKEN_2022_ID: Address = Address::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
const MEMO_ID: Address = Address::from_str_const("MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr");
const SO: &str = "build/vault.so";
const STATE_LEN: usize = 744;
const SLOTS: usize = 16;
const NO_FREQ: u32 = u32::MAX;

type Ledger = [(Address, u64); SLOTS];
type Res = Result<(), TransactionError>;

// ---------------------------------------------------------------------------------------------
// RNG (splitmix64)
// ---------------------------------------------------------------------------------------------

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn pct(&mut self, p: u64) -> bool {
        self.below(100) < p
    }
    fn addr(&mut self) -> Address {
        let mut b = [0u8; 32];
        for c in b.chunks_mut(8) {
            c.copy_from_slice(&self.next().to_le_bytes());
        }
        Address::new_from_array(b)
    }
    fn pick<T: Copy>(&mut self, v: &[T]) -> T {
        v[self.below(v.len() as u64) as usize]
    }
}

// ---------------------------------------------------------------------------------------------
// SPL Token layouts (classic program, public layout)
// ---------------------------------------------------------------------------------------------

fn mint_bytes(decimals: u8, initialized: bool, freeze: Option<Address>) -> Vec<u8> {
    let mut d = vec![0u8; 82];
    d[0..4].copy_from_slice(&1u32.to_le_bytes());
    d[4..36].copy_from_slice(&[0x11; 32]);
    d[36..44].copy_from_slice(&u64::MAX.to_le_bytes());
    d[44] = decimals;
    d[45] = initialized as u8;
    if let Some(f) = freeze {
        d[46..50].copy_from_slice(&1u32.to_le_bytes());
        d[50..82].copy_from_slice(f.as_ref());
    }
    d
}

fn token_bytes(mint: &Address, owner: &Address, amount: u64, delegate: Option<(Address, u64)>, state: u8, close: Option<Address>) -> Vec<u8> {
    let mut d = vec![0u8; 165];
    d[0..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(owner.as_ref());
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    if let Some((dl, amt)) = delegate {
        d[72..76].copy_from_slice(&1u32.to_le_bytes());
        d[76..108].copy_from_slice(dl.as_ref());
        d[121..129].copy_from_slice(&amt.to_le_bytes());
    }
    d[108] = state;
    if let Some(c) = close {
        d[129..133].copy_from_slice(&1u32.to_le_bytes());
        d[133..165].copy_from_slice(c.as_ref());
    }
    d
}

fn put(svm: &mut LiteSVM, key: Address, owner: Address, data: Vec<u8>) {
    let lamports = svm.minimum_balance_for_rent_exemption(data.len());
    svm.set_account(key, Account { lamports, data, owner, executable: false, rent_epoch: 0 }).unwrap();
}

fn token_amount(svm: &LiteSVM, key: &Address) -> u64 {
    let acc = svm.get_account(key).unwrap_or_else(|| panic!("token account {key} missing"));
    u64::from_le_bytes(acc.data[64..72].try_into().unwrap())
}

/// SPL Token `Transfer` (unchecked), used for direct donations.
fn spl_transfer(src: Address, dst: Address, authority: Address, amount: u64) -> Instruction {
    let mut data = vec![3u8];
    data.extend(amount.to_le_bytes());
    Instruction::new_with_bytes(
        TOKEN_ID,
        &data,
        vec![AccountMeta::new(src, false), AccountMeta::new(dst, false), AccountMeta::new_readonly(authority, true)],
    )
}

fn system_transfer(from: Address, to: Address, lamports: u64) -> Instruction {
    let mut data = 2u32.to_le_bytes().to_vec();
    data.extend(lamports.to_le_bytes());
    Instruction::new_with_bytes(SYSTEM_ID, &data, vec![AccountMeta::new(from, true), AccountMeta::new(to, false)])
}

// ---------------------------------------------------------------------------------------------
// Vault instruction encodings (from the module doc comment)
// ---------------------------------------------------------------------------------------------

fn wr(k: Address) -> AccountMeta {
    AccountMeta::new(k, false)
}
fn r(k: Address) -> AccountMeta {
    AccountMeta::new_readonly(k, false)
}
fn s(k: Address) -> AccountMeta {
    AccountMeta::new_readonly(k, true)
}
fn ws(k: Address) -> AccountMeta {
    AccountMeta::new(k, true)
}

fn amt_data(op: u8, slot: u8, amount: u64) -> Vec<u8> {
    let mut d = vec![op, slot];
    d.extend(amount.to_le_bytes());
    d
}

fn transfer_data(from: u8, to: u8, amount: u64) -> Vec<u8> {
    let mut d = vec![3, from, to];
    d.extend(amount.to_le_bytes());
    d
}

fn vix(metas: Vec<AccountMeta>, data: Vec<u8>) -> Instruction {
    Instruction::new_with_bytes(VAULT_ID, &data, metas)
}

fn state_of(mint: &Address, validator: &Address) -> (Address, u8) {
    pda(&[b"state", mint.as_ref(), validator.as_ref()], &VAULT_ID)
}
fn auth_of(state: &Address) -> (Address, u8) {
    pda(&[b"auth", state.as_ref()], &VAULT_ID)
}

fn init_metas(payer: Address, state: Address, mint: Address, vault: Address) -> Vec<AccountMeta> {
    vec![ws(payer), wr(state), r(mint), r(vault), r(SYSTEM_ID)]
}

/// `[4, commit_frequency_ms u32]` ++ `trailing` (documented as ignored; the program always
/// delegates to the stored validator).
fn delegate_ix(payer: Address, state: Address, trailing: &[u8]) -> Instruction {
    let mut data = vec![4u8];
    data.extend(NO_FREQ.to_le_bytes());
    data.extend(trailing);
    vix(
        vec![
            ws(payer),
            wr(state),
            r(VAULT_ID),
            wr(pda(&[b"buffer", state.as_ref()], &VAULT_ID).0),
            wr(dlp_api::pda::delegation_record_pda_from_delegated_account(&state)),
            wr(dlp_api::pda::delegation_metadata_pda_from_delegated_account(&state)),
            r(SYSTEM_ID),
            r(DLP_ID),
        ],
        data,
    )
}

/// Trailing bytes in the pre-pinning wire format, naming `validator`.
fn pick_validator(validator: &Address) -> Vec<u8> {
    let mut d = vec![1u8];
    d.extend(validator.as_ref());
    d
}

fn init_data(validator: &Address) -> Vec<u8> {
    let mut d = vec![0u8];
    d.extend(validator.as_ref());
    d
}

/// The validator named in the delegation program's record for `state`.
fn record_validator(svm: &LiteSVM, state: &Address) -> Address {
    let rec = svm
        .get_account(&dlp_api::pda::delegation_record_pda_from_delegated_account(state))
        .expect("delegation record");
    assert_eq!(rec.owner, DLP_ID, "delegation record owner");
    Address::new_from_array(rec.data[8..40].try_into().unwrap())
}

fn commit_ix(payer: Address, state: Address, undelegate: bool) -> Instruction {
    vix(vec![ws(payer), r(MAGIC_ID), wr(MAGIC_CONTEXT_ID), wr(state)], vec![if undelegate { 6 } else { 5 }])
}

// ---------------------------------------------------------------------------------------------
// Execution with the "rejected ⇒ nothing mutated" check
// ---------------------------------------------------------------------------------------------

fn snapshot(svm: &LiteSVM, keys: &[Address]) -> Vec<Option<Account>> {
    keys.iter().map(|k| svm.get_account(k).filter(|a| a.lamports > 0 || !a.data.is_empty())).collect()
}

/// Send `ixs` (fee payer `payer`, signature checks off) on the base layer, or on the ER simulation
/// when `er` lists the delegated accounts. On failure every account of every instruction except the
/// fee payer must be byte-identical.
fn attempt(svm: &mut LiteSVM, payer: &Keypair, ixs: &[Instruction], er: Option<&[Address]>) -> Res {
    let mut keys: Vec<Address> = ixs.iter().flat_map(|ix| ix.accounts.iter().map(|m| m.pubkey)).collect();
    keys.sort();
    keys.dedup();
    keys.retain(|k| *k != payer.pubkey());
    let before = snapshot(svm, &keys);
    let res = match er {
        Some(d) => send_er(svm, payer, ixs, d),
        None => send(svm, payer, ixs, &[]),
    };
    match res {
        Ok(_) => Ok(()),
        Err(f) => {
            let after = snapshot(svm, &keys);
            for (i, k) in keys.iter().enumerate() {
                assert_eq!(before[i], after[i], "rejected tx mutated {k}\nerr {:?}\n{}", f.err, f.meta.logs.join("\n"));
            }
            Err(f.err)
        }
    }
}

fn code(e: &TransactionError) -> Option<InstructionError> {
    match e {
        TransactionError::InstructionError(_, ie) => Some(ie.clone()),
        _ => None,
    }
}

/// Expect a rejection; with `want = Some(code)` the instruction error must be exactly that.
fn expect_rej(res: Res, want: Option<InstructionError>, ctx: &str) {
    match res {
        Ok(()) => panic!("{ctx}: expected rejection, got success"),
        Err(e) => {
            if let Some(want) = want {
                assert_eq!(code(&e), Some(want.clone()), "{ctx}: wrong error {e:?}, want {want:?}");
            }
        }
    }
}

fn expect_ok(res: Res, ctx: &str) {
    if let Err(e) = res {
        panic!("{ctx}: expected success, got {e:?}");
    }
}

/// Collapse the expected violations: none ⇒ success; one distinct code ⇒ that code; else any error.
fn expectation(violations: &[Option<InstructionError>]) -> Result<(), Option<InstructionError>> {
    if violations.is_empty() {
        return Ok(());
    }
    let first = violations[0].clone();
    if first.is_some() && violations.iter().all(|v| *v == first) {
        Err(first)
    } else {
        Err(None)
    }
}

fn judge(res: Res, exp: Result<(), Option<InstructionError>>, ctx: &str) -> bool {
    match exp {
        Ok(()) => {
            expect_ok(res, ctx);
            true
        }
        Err(want) => {
            expect_rej(res, want, ctx);
            false
        }
    }
}

// ---------------------------------------------------------------------------------------------
// State decoding (documented 712-byte layout)
// ---------------------------------------------------------------------------------------------

struct Decoded {
    bump: u8,
    auth_bump: u8,
    decimals: u8,
    mint: Address,
    vault: Address,
    slots: Ledger,
    validator: Address,
}

fn decode(data: &[u8]) -> Decoded {
    assert_eq!(data.len(), STATE_LEN, "state length");
    let key = |o: usize| Address::new_from_array(data[o..o + 32].try_into().unwrap());
    let mut slots = [(Address::default(), 0u64); SLOTS];
    for (i, slot) in slots.iter_mut().enumerate() {
        let o = 72 + 40 * i;
        *slot = (key(o), u64::from_le_bytes(data[o + 32..o + 40].try_into().unwrap()));
    }
    Decoded { bump: data[0], auth_bump: data[1], decimals: data[2], mint: key(8), vault: key(40), slots, validator: key(712) }
}

fn sum(l: &Ledger) -> u128 {
    l.iter().map(|s| s.1 as u128).sum()
}

fn free(a: &Address) -> bool {
    *a == Address::default()
}

// ---------------------------------------------------------------------------------------------
// World + model
// ---------------------------------------------------------------------------------------------

struct World {
    base: LiteSVM,
    er: LiteSVM,
    relayer: Keypair,
    base_payers: Vec<Keypair>,
    er_payers: Vec<Keypair>,
    validator: Validator,
    mint: Address,
    mint_b: Address,
    decimals: u8,
    state: Address,
    state_bump: u8,
    auth: Address,
    auth_bump: u8,
    vault: Address,
    users: Vec<Address>,
    user_tok: Vec<Address>,
    user_tok_b: Vec<Address>,
    attacker: Address,
    attacker_tok: Address,
    /// A second token account of the mint whose token owner is the vault authority.
    shadow: Address,
    /// Hostile vault candidates for Init: (name, key, expected error if the doc pins it).
    bad_vaults: Vec<(&'static str, Address, Option<InstructionError>)>,
}

struct Model {
    initialized: bool,
    delegated: bool,
    base: Ledger,
    er: Option<Ledger>,
    donations: u64,
    tokens: BTreeMap<Address, u64>,
    delegator: Address,
    commit_id: u64,
}

impl World {
    fn new(rng: &mut Rng, n_users: usize, vault_seed_amount: u64) -> (World, Model) {
        let mut base = base_layer_for(&VAULT_ID, SO);
        let er = er_layer_for(&VAULT_ID, SO);
        let validator = Validator::new(&mut base);
        let relayer = funded(&mut base);
        let base_payers: Vec<Keypair> = (0..3).map(|_| funded(&mut base)).collect();
        let mut er = er;
        let er_payers: Vec<Keypair> = (0..3).map(|_| funded(&mut er)).collect();

        let decimals = rng.below(10) as u8;
        let mint = rng.addr();
        let mint_b = rng.addr();
        put(&mut base, mint, TOKEN_ID, mint_bytes(decimals, true, None));
        put(&mut base, mint_b, TOKEN_ID, mint_bytes(decimals, true, None));
        let (state, state_bump) = state_of(&mint, &validator.pubkey());
        let (auth, auth_bump) = auth_of(&state);
        let mut tokens = BTreeMap::new();

        let vault = rng.addr();
        put(&mut base, vault, TOKEN_ID, token_bytes(&mint, &auth, vault_seed_amount, None, 1, None));
        tokens.insert(vault, vault_seed_amount);

        let mut users = Vec::new();
        let mut user_tok = Vec::new();
        let mut user_tok_b = Vec::new();
        for _ in 0..n_users {
            let u = rng.addr();
            let t = rng.addr();
            let tb = rng.addr();
            let bal = 1 + rng.below(5_000);
            put(&mut base, t, TOKEN_ID, token_bytes(&mint, &u, bal, None, 1, None));
            put(&mut base, tb, TOKEN_ID, token_bytes(&mint_b, &u, 1_000, None, 1, None));
            tokens.insert(t, bal);
            tokens.insert(tb, 1_000);
            users.push(u);
            user_tok.push(t);
            user_tok_b.push(tb);
        }
        let attacker = rng.addr();
        let attacker_tok = rng.addr();
        put(&mut base, attacker_tok, TOKEN_ID, token_bytes(&mint, &attacker, 777, None, 1, None));
        tokens.insert(attacker_tok, 777);
        let shadow = rng.addr();
        put(&mut base, shadow, TOKEN_ID, token_bytes(&mint, &auth, 0, None, 1, None));
        tokens.insert(shadow, 0);

        let mut bad_vaults = Vec::new();
        let mut bad = |base: &mut LiteSVM, name, owner: Address, data: Vec<u8>, want: Option<InstructionError>| {
            let k = rng.addr();
            put(base, k, owner, data);
            bad_vaults.push((name, k, want));
        };
        use InstructionError::*;
        bad(&mut base, "vault with delegate", TOKEN_ID, token_bytes(&mint, &auth, 0, Some((attacker, 5)), 1, None), Some(InvalidAccountData));
        bad(&mut base, "vault with close authority", TOKEN_ID, token_bytes(&mint, &auth, 0, None, 1, Some(attacker)), Some(InvalidAccountData));
        bad(&mut base, "frozen vault", TOKEN_ID, token_bytes(&mint, &auth, 0, None, 2, None), Some(InvalidAccountData));
        bad(&mut base, "uninitialized vault", TOKEN_ID, token_bytes(&mint, &auth, 0, None, 0, None), Some(InvalidAccountData));
        bad(&mut base, "vault of wrong mint", TOKEN_ID, token_bytes(&mint_b, &auth, 0, None, 1, None), Some(InvalidAccountData));
        bad(&mut base, "vault with token owner = attacker", TOKEN_ID, token_bytes(&mint, &attacker, 0, None, 1, None), None);
        bad(&mut base, "vault owned by Token-2022", TOKEN_2022_ID, token_bytes(&mint, &auth, 0, None, 1, None), Some(IllegalOwner));
        bad(&mut base, "vault owned by memo program", MEMO_ID, token_bytes(&mint, &auth, 0, None, 1, None), Some(IllegalOwner));
        bad(&mut base, "vault owned by system program", SYSTEM_ID, token_bytes(&mint, &auth, 0, None, 1, None), Some(IllegalOwner));
        bad(&mut base, "vault 166 bytes", TOKEN_ID, {
            let mut d = token_bytes(&mint, &auth, 0, None, 1, None);
            d.push(0);
            d
        }, Some(InvalidAccountData));
        bad(&mut base, "vault 82 bytes (a mint)", TOKEN_ID, mint_bytes(decimals, true, None), Some(InvalidAccountData));
        bad_vaults.push(("attacker's token account as vault", attacker_tok, None));

        let model = Model {
            initialized: false,
            delegated: false,
            base: [(Address::default(), 0); SLOTS],
            er: None,
            donations: vault_seed_amount,
            tokens,
            delegator: Address::default(),
            commit_id: 0,
        };
        let world = World {
            base,
            er,
            relayer,
            base_payers,
            er_payers,
            validator,
            mint,
            mint_b,
            decimals,
            state,
            state_bump,
            auth,
            auth_bump,
            vault,
            users,
            user_tok,
            user_tok_b,
            attacker,
            attacker_tok,
            shadow,
            bad_vaults,
        };
        (world, model)
    }

    fn deposit_metas(&self, user: Address, user_tok: Address) -> Vec<AccountMeta> {
        vec![s(user), wr(self.state), wr(user_tok), wr(self.vault), r(self.mint), r(TOKEN_ID)]
    }
    fn withdraw_metas(&self, user: Address, dst: Address) -> Vec<AccountMeta> {
        vec![s(user), wr(self.state), wr(dst), wr(self.vault), r(self.mint), r(TOKEN_ID), r(self.auth)]
    }
    fn transfer_metas(&self, user: Address) -> Vec<AccountMeta> {
        vec![s(user), wr(self.state)]
    }

    fn init_data(&self) -> Vec<u8> {
        init_data(&self.validator.pubkey())
    }

    fn er_send(&mut self, payer: &Keypair, ixs: &[Instruction]) -> Res {
        let delegated = [self.state];
        attempt(&mut self.er, payer, ixs, Some(&delegated))
    }

    fn base_send(&mut self, ixs: &[Instruction]) -> Res {
        attempt(&mut self.base, &self.relayer, ixs, None)
    }

    fn init(&mut self) -> Res {
        let ix = vix(init_metas(self.relayer.pubkey(), self.state, self.mint, self.vault), self.init_data());
        self.base_send(&[ix])
    }

    fn check(&self, m: &Model, ctx: &str) {
        let acc = self.base.get_account(&self.state).filter(|a| a.lamports > 0 || !a.data.is_empty());
        if !m.initialized {
            if let Some(acc) = acc {
                assert!(acc.data.is_empty() && acc.owner == SYSTEM_ID, "{ctx}: state created without a successful Init: {acc:?}");
            }
        } else {
            let acc = acc.unwrap_or_else(|| panic!("{ctx}: state missing"));
            let want_owner = if m.delegated { DLP_ID } else { VAULT_ID };
            if m.delegated {
                assert_eq!(record_validator(&self.base, &self.state), self.validator.pubkey(), "{ctx}: delegated to the stored validator");
            }
            assert_eq!(acc.owner, want_owner, "{ctx}: state owner");
            self.check_state(&acc.data, &m.base, &format!("{ctx} [base]"));
            assert!(acc.lamports >= self.base.minimum_balance_for_rent_exemption(STATE_LEN), "{ctx}: state rent-exempt");
        }
        if let Some(er_ledger) = &m.er {
            let acc = self.er.get_account(&self.state).expect("ER state");
            assert_eq!(acc.owner, VAULT_ID, "{ctx}: ER state owner");
            self.check_state(&acc.data, er_ledger, &format!("{ctx} [ER]"));
            assert_eq!(sum(er_ledger), sum(&m.base), "{ctx}: ER transfers conserve the ledger sum");
        }
        for (k, amt) in &m.tokens {
            assert_eq!(token_amount(&self.base, k), *amt, "{ctx}: token balance of {k}");
        }
        let vault_amt = token_amount(&self.base, &self.vault) as u128;
        let active = m.er.as_ref().unwrap_or(&m.base);
        assert!(vault_amt >= sum(active), "{ctx}: vault.amount {vault_amt} < Σ balances {}", sum(active));
        assert_eq!(vault_amt, sum(active) + m.donations as u128, "{ctx}: vault.amount == Σ balances + donations");
    }

    fn check_state(&self, data: &[u8], ledger: &Ledger, ctx: &str) {
        let d = decode(data);
        assert_eq!(d.bump, self.state_bump, "{ctx}: bump");
        assert_eq!(d.auth_bump, self.auth_bump, "{ctx}: auth_bump");
        assert_eq!(d.decimals, self.decimals, "{ctx}: decimals");
        assert_eq!(d.mint, self.mint, "{ctx}: mint");
        assert_eq!(d.vault, self.vault, "{ctx}: vault");
        assert_eq!(d.validator, self.validator.pubkey(), "{ctx}: stored validator");
        for i in 0..SLOTS {
            assert_eq!(d.slots[i], ledger[i], "{ctx}: slot {i}");
            assert!(!(free(&d.slots[i].0) && d.slots[i].1 != 0), "{ctx}: free slot {i} holds a balance");
        }
    }
}

fn mirror(from: &LiteSVM, to: &mut LiteSVM, key: &Address) {
    if let Some(acc) = from.get_account(key) {
        to.set_account(*key, acc).unwrap();
    }
}

// ---------------------------------------------------------------------------------------------
// Randomized stateful runs
// ---------------------------------------------------------------------------------------------

fn owned_slots(l: &Ledger, u: &Address) -> Vec<usize> {
    (0..SLOTS).filter(|&i| l[i].0 == *u).collect()
}
fn free_slots(l: &Ledger) -> Vec<usize> {
    (0..SLOTS).filter(|&i| free(&l[i].0)).collect()
}

fn gen_amount(rng: &mut Rng, bal: u64) -> u64 {
    match rng.below(10) {
        0 => 0,
        1 => bal.saturating_add(1 + rng.below(3)),
        2 => u64::MAX,
        3 => bal,
        _ => {
            if bal == 0 {
                rng.below(3)
            } else {
                1 + rng.below(bal)
            }
        }
    }
}

fn deposit_violations(l: &Ledger, u: &Address, slot: usize, amount: u64, tok_bal: u64) -> Vec<Option<InstructionError>> {
    let mut v = Vec::new();
    if amount == 0 {
        v.push(Some(InstructionError::InvalidArgument));
    }
    if slot >= SLOTS {
        v.push(Some(InstructionError::InvalidArgument));
        return v;
    }
    if !free(&l[slot].0) && l[slot].0 != *u {
        v.push(Some(InstructionError::MissingRequiredSignature));
    }
    if amount > tok_bal {
        v.push(None);
    }
    v
}

fn withdraw_violations(l: &Ledger, u: &Address, slot: usize, amount: u64) -> Vec<Option<InstructionError>> {
    let mut v = Vec::new();
    if amount == 0 {
        v.push(Some(InstructionError::InvalidArgument));
    }
    if slot >= SLOTS {
        v.push(Some(InstructionError::InvalidArgument));
        return v;
    }
    if l[slot].0 != *u {
        v.push(Some(InstructionError::MissingRequiredSignature));
    }
    if l[slot].1 < amount {
        v.push(Some(InstructionError::InsufficientFunds));
    }
    v
}

fn transfer_violations(l: &Ledger, u: &Address, from: usize, to: usize, amount: u64) -> Vec<Option<InstructionError>> {
    let mut v = Vec::new();
    if amount == 0 {
        v.push(Some(InstructionError::InvalidArgument));
    }
    if from >= SLOTS || to >= SLOTS {
        v.push(Some(InstructionError::InvalidArgument));
        return v;
    }
    if l[from].0 != *u {
        v.push(Some(InstructionError::MissingRequiredSignature));
    }
    if free(&l[to].0) || to == from {
        v.push(Some(InstructionError::InvalidArgument));
    }
    if l[from].1 < amount {
        v.push(Some(InstructionError::InsufficientFunds));
    }
    v
}

/// Random (user, slot, amount) for a transfer on `l`.
fn gen_transfer(rng: &mut Rng, w: &World, l: &Ledger) -> (usize, usize, usize, u64) {
    let ui = rng.below(w.users.len() as u64) as usize;
    let mine = owned_slots(l, &w.users[ui]);
    let from = if !mine.is_empty() && rng.pct(80) { rng.pick(&mine) } else { rng.below(SLOTS as u64 + 1) as usize };
    let claimed: Vec<usize> = (0..SLOTS).filter(|&i| !free(&l[i].0) && i != from).collect();
    let to = if !claimed.is_empty() && rng.pct(80) { rng.pick(&claimed) } else { rng.below(SLOTS as u64) as usize };
    let bal = if from < SLOTS { l[from].1 } else { 0 };
    (ui, from, to, gen_amount(rng, bal))
}

fn apply_transfer(l: &mut Ledger, from: usize, to: usize, amount: u64) {
    l[from].1 -= amount;
    l[to].1 += amount;
}

/// A would-be-valid deposit: (user index, slot, amount) or None if no user can deposit.
fn valid_deposit(rng: &mut Rng, w: &World, m: &Model) -> Option<(usize, usize, u64)> {
    for _ in 0..8 {
        let ui = rng.below(w.users.len() as u64) as usize;
        let bal = m.tokens[&w.user_tok[ui]];
        let mut slots = owned_slots(&m.base, &w.users[ui]);
        slots.extend(free_slots(&m.base));
        if bal > 0 && !slots.is_empty() {
            return Some((ui, rng.pick(&slots), 1 + rng.below(bal)));
        }
    }
    None
}

/// A would-be-valid withdraw: (user index, slot, amount).
fn valid_withdraw(rng: &mut Rng, w: &World, l: &Ledger) -> Option<(usize, usize, u64)> {
    let funded: Vec<usize> = (0..SLOTS).filter(|&i| !free(&l[i].0) && l[i].1 > 0).collect();
    if funded.is_empty() {
        return None;
    }
    let slot = rng.pick(&funded);
    let ui = w.users.iter().position(|u| *u == l[slot].0)?;
    Some((ui, slot, 1 + rng.below(l[slot].1)))
}

fn random_run(seed: u64, steps: usize) {
    let mut rng = Rng(seed);
    let seed_amount = if rng.pct(50) { rng.below(1_000) } else { 0 };
    let (mut w, mut m) = World::new(&mut rng, 4, seed_amount);
    if rng.pct(50) {
        // Pre-fund the state address (allowed by the doc).
        let ix = system_transfer(w.relayer.pubkey(), w.state, 1 + rng.below(5_000_000));
        expect_ok(w.base_send(&[ix]), "prefund state");
    }
    let mut stats: BTreeMap<&'static str, (u32, u32)> = BTreeMap::new();
    w.check(&m, &format!("seed {seed} setup"));

    for step in 0..steps {
        let ctx_base = format!("seed {seed} step {step}");
        let (name, okd): (&'static str, bool) = if !m.initialized {
            pre_init_step(&mut rng, &mut w, &mut m, &ctx_base)
        } else if !m.delegated {
            base_step(&mut rng, &mut w, &mut m, &ctx_base)
        } else {
            delegated_step(&mut rng, &mut w, &mut m, &ctx_base)
        };
        let e = stats.entry(name).or_default();
        if okd {
            e.0 += 1;
        } else {
            e.1 += 1;
        }
        w.check(&m, &format!("{ctx_base} after {name}"));
    }
    eprintln!("seed {seed}: (ok, rejected) per op: {stats:?}");
    assert!(m.initialized, "seed {seed}: never initialized");
}

fn pre_init_step(rng: &mut Rng, w: &mut World, m: &mut Model, ctx: &str) -> (&'static str, bool) {
    use InstructionError::*;
    let roll = rng.below(100);
    if roll < 8 {
        let ok = judge(w.init(), Ok(()), &format!("{ctx}: init"));
        m.initialized = true;
        return ("init", ok);
    }
    if roll < 75 {
        let i = rng.below(w.bad_vaults.len() as u64) as usize;
        let (name, key, want) = w.bad_vaults[i].clone();
        let ix = vix(init_metas(w.relayer.pubkey(), w.state, w.mint, key), w.init_data());
        expect_rej(w.base_send(&[ix]), want, &format!("{ctx}: init with {name}"));
        return ("init-bad-vault", false);
    }
    let payer = w.relayer.pubkey();
    let (metas, data, want, name): (Vec<AccountMeta>, Vec<u8>, Option<InstructionError>, &'static str) = match rng.below(9) {
        7 => {
            let mut d = w.init_data();
            d.truncate(1 + rng.below(32) as usize);
            (init_metas(payer, w.state, w.mint, w.vault), d, Some(InvalidInstructionData), "init-short-data")
        }
        8 => (init_metas(payer, w.state, w.mint, w.vault), init_data(&Address::default()), Some(InvalidArgument), "init-zero-validator"),
        0 => (init_metas(payer, state_of(&w.mint_b, &w.validator.pubkey()).0, w.mint, w.vault), w.init_data(), Some(InvalidSeeds), "init-noncanonical-state"),
        1 => (init_metas(payer, rng.addr(), w.mint, w.vault), w.init_data(), Some(InvalidSeeds), "init-random-state"),
        2 => {
            let mut v = init_metas(payer, w.state, w.mint, w.vault);
            v[4] = r(MEMO_ID);
            (v, w.init_data(), None, "init-fake-system")
        }
        3 => (init_metas(payer, w.state, w.mint, w.mint), w.init_data(), Some(InvalidAccountData), "init-dup-vault=mint"),
        4 => (init_metas(payer, w.state, w.mint_b, w.vault), w.init_data(), None, "init-wrong-mint"),
        5 => (w.deposit_metas(w.users[0], w.user_tok[0]), amt_data(1, 0, 1), Some(IllegalOwner), "deposit-before-init"),
        _ => (w.withdraw_metas(w.users[0], w.user_tok[0]), amt_data(2, 0, 1), Some(IllegalOwner), "withdraw-before-init"),
    };
    let res = w.base_send(&[vix(metas, data)]);
    expect_rej(res, want, &format!("{ctx}: {name}"));
    (name, false)
}

fn base_step(rng: &mut Rng, w: &mut World, m: &mut Model, ctx: &str) -> (&'static str, bool) {
    use InstructionError::*;
    let roll = rng.below(100);
    if roll < 22 {
        // Deposit with random parameters.
        let ui = rng.below(w.users.len() as u64) as usize;
        let u = w.users[ui];
        let tok = w.user_tok[ui];
        let bal = m.tokens[&tok];
        let mine = owned_slots(&m.base, &u);
        let frees = free_slots(&m.base);
        let slot = match rng.below(10) {
            0..=5 if !mine.is_empty() => rng.pick(&mine),
            0..=7 if !frees.is_empty() => rng.pick(&frees),
            8 => 16 + rng.below(240) as usize,
            _ => rng.below(SLOTS as u64) as usize,
        };
        let amount = gen_amount(rng, bal);
        let exp = expectation(&deposit_violations(&m.base, &u, slot, amount, bal));
        let res = w.base_send(&[vix(w.deposit_metas(u, tok), amt_data(1, slot as u8, amount))]);
        let ok = judge(res, exp, &format!("{ctx}: deposit u{ui} slot {slot} amount {amount} (bal {bal})"));
        if ok {
            m.base[slot].0 = u;
            m.base[slot].1 += amount;
            *m.tokens.get_mut(&tok).unwrap() -= amount;
            *m.tokens.get_mut(&w.vault).unwrap() += amount;
        }
        return ("deposit", ok);
    }
    if roll < 42 {
        let ui = rng.below(w.users.len() as u64) as usize;
        let u = w.users[ui];
        let mine = owned_slots(&m.base, &u);
        let slot = if !mine.is_empty() && rng.pct(70) { rng.pick(&mine) } else { rng.below(SLOTS as u64 + 1) as usize };
        let bal = if slot < SLOTS { m.base[slot].1 } else { 0 };
        let amount = gen_amount(rng, bal);
        let mut dsts = w.user_tok.clone();
        dsts.push(w.attacker_tok);
        let dst = rng.pick(&dsts);
        let exp = expectation(&withdraw_violations(&m.base, &u, slot, amount));
        let res = w.base_send(&[vix(w.withdraw_metas(u, dst), amt_data(2, slot as u8, amount))]);
        let ok = judge(res, exp, &format!("{ctx}: withdraw u{ui} slot {slot} amount {amount} (bal {bal})"));
        if ok {
            m.base[slot].1 -= amount;
            *m.tokens.get_mut(&dst).unwrap() += amount;
            *m.tokens.get_mut(&w.vault).unwrap() -= amount;
        }
        return ("withdraw", ok);
    }
    if roll < 52 {
        let (ui, from, to, amount) = gen_transfer(rng, w, &m.base);
        let exp = expectation(&transfer_violations(&m.base, &w.users[ui], from, to, amount));
        let res = w.base_send(&[vix(w.transfer_metas(w.users[ui]), transfer_data(from as u8, to as u8, amount))]);
        let ok = judge(res, exp, &format!("{ctx}: base transfer u{ui} {from}->{to} amount {amount}"));
        if ok {
            apply_transfer(&mut m.base, from, to, amount);
        }
        return ("transfer", ok);
    }
    if roll < 57 {
        return donate(rng, w, m, ctx);
    }
    if roll < 75 {
        return hostile_deposit(rng, w, m, ctx);
    }
    if roll < 92 {
        return hostile_withdraw(rng, w, m, ctx);
    }
    if roll < 95 {
        // Re-init with valid data, short data, or a zero validator: all must fail (and the
        // stored validator must not change).
        let (data, want) = match rng.below(3) {
            0 => (w.init_data(), Some(AccountAlreadyInitialized)),
            1 => (w.init_data()[..1 + rng.below(32) as usize].to_vec(), None),
            _ => (init_data(&Address::default()), None),
        };
        let ix = vix(init_metas(w.relayer.pubkey(), w.state, w.mint, w.vault), data);
        expect_rej(w.base_send(&[ix]), want, &format!("{ctx}: re-init"));
        let other = Validator::new(&mut w.base);
        let ix = vix(init_metas(w.relayer.pubkey(), w.state, w.mint, w.vault), init_data(&other.pubkey()));
        expect_rej(w.base_send(&[ix]), Some(AccountAlreadyInitialized), &format!("{ctx}: re-init with another validator"));
        return ("re-init", false);
    }
    // Delegate by a random payer to our validator; then open the ER session.
    let payer = w.base_payers[rng.below(3) as usize].insecure_clone();
    let trailing = match rng.below(4) {
        0 => vec![],
        1 => pick_validator(&rng.addr()),
        2 => pick_validator(&w.base_payers[0].pubkey()),
        _ => (0..rng.below(40)).map(|_| rng.below(256) as u8).collect(),
    };
    let ix = delegate_ix(payer.pubkey(), w.state, &trailing);
    let res = attempt(&mut w.base, &payer, &[ix], None);
    expect_ok(res, &format!("{ctx}: delegate (trailing {} bytes)", trailing.len()));
    assert_eq!(record_validator(&w.base, &w.state), w.validator.pubkey(), "{ctx}: delegated to the stored validator");
    m.delegated = true;
    m.delegator = payer.pubkey();
    m.commit_id = 0;
    clone_account(&w.base, &mut w.er, &w.state, &VAULT_ID);
    m.er = Some(m.base);
    ("delegate", true)
}

fn donate(rng: &mut Rng, w: &mut World, m: &mut Model, ctx: &str) -> (&'static str, bool) {
    let ui = rng.below(w.users.len() as u64) as usize;
    let tok = w.user_tok[ui];
    let bal = m.tokens[&tok];
    if bal == 0 {
        return ("donate", false);
    }
    let amount = 1 + rng.below(bal.min(50));
    let res = w.base_send(&[spl_transfer(tok, w.vault, w.users[ui], amount)]);
    expect_ok(res, &format!("{ctx}: donation"));
    *m.tokens.get_mut(&tok).unwrap() -= amount;
    *m.tokens.get_mut(&w.vault).unwrap() += amount;
    m.donations += amount;
    ("donate", true)
}

fn hostile_deposit(rng: &mut Rng, w: &mut World, m: &mut Model, ctx: &str) -> (&'static str, bool) {
    use InstructionError::*;
    let Some((ui, slot, amount)) = valid_deposit(rng, w, m) else {
        return ("hostile-deposit-skipped", false);
    };
    let u = w.users[ui];
    let tok = w.user_tok[ui];
    let mut metas = w.deposit_metas(u, tok);
    let mut data = amt_data(1, slot as u8, amount);
    let variant = rng.below(16);
    let (want, name): (Option<InstructionError>, &str) = match variant {
        0 => {
            metas[4] = r(w.mint_b);
            (Some(InvalidAccountData), "wrong mint")
        }
        1 => {
            metas[3] = wr(w.attacker_tok);
            (Some(InvalidAccountData), "attacker token account as vault")
        }
        2 => {
            metas[3] = wr(w.shadow);
            (Some(InvalidAccountData), "auth-owned shadow account as vault")
        }
        3 => {
            metas[5] = r(TOKEN_2022_ID);
            (Some(IncorrectProgramId), "Token-2022 program")
        }
        4 => {
            metas[5] = r(MEMO_ID);
            (Some(IncorrectProgramId), "fake token program")
        }
        5 => {
            metas[0].is_signer = false;
            (Some(MissingRequiredSignature), "non-signer user")
        }
        6 => {
            data = amt_data(1, slot as u8, 0);
            (Some(InvalidArgument), "zero amount")
        }
        7 => {
            data = amt_data(1, (16 + rng.below(240)) as u8, amount);
            (Some(InvalidArgument), "slot out of range")
        }
        8 => {
            metas[2] = wr(w.vault);
            (Some(InvalidAccountData), "user_token = vault")
        }
        9 => {
            let vi = (ui + 1) % w.users.len();
            metas[2] = wr(w.user_tok[vi]);
            let amount = amount.min(m.tokens[&w.user_tok[vi]]).max(1);
            data = amt_data(1, slot as u8, amount);
            (None, "victim's token account")
        }
        10 => {
            metas[2] = wr(w.user_tok_b[ui]);
            (None, "user token of other mint")
        }
        11 => {
            metas[1] = r(w.state);
            (Some(InvalidAccountData), "state read-only")
        }
        12 => {
            data.truncate(9);
            (Some(InvalidInstructionData), "short data")
        }
        13 => {
            metas.truncate(5);
            (Some(NotEnoughAccountKeys), "missing token program")
        }
        14 => {
            metas[0] = s(tok);
            (Some(InvalidAccountData), "user = user_token (duplicate)")
        }
        _ => {
            // Slot claimed by someone else.
            let others: Vec<usize> = (0..SLOTS).filter(|&i| !free(&m.base[i].0) && m.base[i].0 != u).collect();
            if others.is_empty() {
                return ("hostile-deposit-skipped", false);
            }
            data = amt_data(1, rng.pick(&others) as u8, amount);
            (Some(MissingRequiredSignature), "slot owned by another user")
        }
    };
    let res = w.base_send(&[vix(metas, data)]);
    expect_rej(res, want, &format!("{ctx}: hostile deposit ({name})"));
    ("hostile-deposit", false)
}

fn hostile_withdraw(rng: &mut Rng, w: &mut World, m: &mut Model, ctx: &str) -> (&'static str, bool) {
    use InstructionError::*;
    let Some((ui, slot, amount)) = valid_withdraw(rng, w, &m.base) else {
        // No balances yet: any withdraw must fail.
        let ui = rng.below(w.users.len() as u64) as usize;
        let res = w.base_send(&[vix(w.withdraw_metas(w.users[ui], w.user_tok[ui]), amt_data(2, rng.below(16) as u8, 1))]);
        expect_rej(res, None, &format!("{ctx}: withdraw from empty ledger"));
        return ("hostile-withdraw", false);
    };
    let u = w.users[ui];
    let dst = w.user_tok[ui];
    let mut metas = w.withdraw_metas(u, dst);
    let mut data = amt_data(2, slot as u8, amount);
    let (want, name): (Option<InstructionError>, &str) = match rng.below(17) {
        0 => {
            data = amt_data(2, slot as u8, m.base[slot].1 + 1 + rng.below(1000));
            (Some(InsufficientFunds), "more than balance")
        }
        1 => {
            // Another user (or the attacker) withdraws this user's balance.
            let thief = if rng.pct(50) { w.attacker } else { w.users[(ui + 1) % w.users.len()] };
            metas = w.withdraw_metas(thief, w.attacker_tok);
            (Some(MissingRequiredSignature), "someone else's balance")
        }
        2 => {
            metas[2] = wr(w.vault);
            (Some(InvalidAccountData), "destination = vault")
        }
        3 => {
            metas[3] = wr(w.attacker_tok);
            (Some(InvalidAccountData), "attacker token account as vault")
        }
        4 => {
            metas[3] = wr(w.shadow);
            (Some(InvalidAccountData), "shadow account as vault")
        }
        5 => {
            metas[4] = r(w.mint_b);
            (Some(InvalidAccountData), "wrong mint")
        }
        6 => {
            metas[5] = r(TOKEN_2022_ID);
            (Some(IncorrectProgramId), "Token-2022 program")
        }
        7 => {
            metas[5] = r(MEMO_ID);
            (Some(IncorrectProgramId), "fake token program")
        }
        8 => {
            metas[6] = r(w.attacker);
            (None, "attacker as vault authority")
        }
        9 => {
            metas[6] = r(auth_of(&state_of(&w.mint_b, &w.validator.pubkey()).0).0);
            (None, "other vault's authority")
        }
        10 => {
            metas[0].is_signer = false;
            (Some(MissingRequiredSignature), "non-signer user")
        }
        11 => {
            data = amt_data(2, slot as u8, 0);
            (Some(InvalidArgument), "zero amount")
        }
        12 => {
            metas[2] = wr(w.user_tok_b[ui]);
            (None, "destination of other mint")
        }
        13 => {
            metas[2] = wr(w.state);
            (Some(InvalidAccountData), "destination = state (duplicate)")
        }
        14 => {
            metas[1] = r(w.state);
            (Some(InvalidAccountData), "state read-only")
        }
        15 => {
            data = amt_data(2, (16 + rng.below(240)) as u8, amount);
            (Some(InvalidArgument), "slot out of range")
        }
        _ => {
            metas[6] = r(w.vault);
            (Some(InvalidAccountData), "vault authority = vault (duplicate)")
        }
    };
    let res = w.base_send(&[vix(metas, data)]);
    expect_rej(res, want, &format!("{ctx}: hostile withdraw ({name})"));
    ("hostile-withdraw", false)
}

fn delegated_step(rng: &mut Rng, w: &mut World, m: &mut Model, ctx: &str) -> (&'static str, bool) {
    use InstructionError::*;
    let roll = rng.below(100);
    let er_payer = w.er_payers[rng.below(3) as usize].insecure_clone();
    let delegated = [w.state];
    if roll < 35 {
        let l = m.er.unwrap();
        let (ui, from, to, amount) = gen_transfer(rng, w, &l);
        let exp = expectation(&transfer_violations(&l, &w.users[ui], from, to, amount));
        let ix = vix(w.transfer_metas(w.users[ui]), transfer_data(from as u8, to as u8, amount));
        let res = attempt(&mut w.er, &er_payer, &[ix], Some(&delegated));
        let ok = judge(res, exp, &format!("{ctx}: ER transfer u{ui} {from}->{to} amount {amount}"));
        if ok {
            apply_transfer(m.er.as_mut().unwrap(), from, to, amount);
        }
        return ("er-transfer", ok);
    }
    if roll < 43 {
        // Deposit / withdraw on the ER with the documented metas: the ER rejects the writable vault.
        let ui = rng.below(w.users.len() as u64) as usize;
        let ix = if rng.pct(50) {
            vix(w.deposit_metas(w.users[ui], w.user_tok[ui]), amt_data(1, 0, 1))
        } else {
            vix(w.withdraw_metas(w.users[ui], w.user_tok[ui]), amt_data(2, 0, 1))
        };
        expect_rej(attempt(&mut w.er, &er_payer, &[ix], Some(&delegated)), None, &format!("{ctx}: ER deposit/withdraw"));
        return ("er-custody-op", false);
    }
    if roll < 50 {
        // Same, but with the base-layer token accounts cloned read-only into the ER and passed
        // read-only so the ER writable rule does not stop it; the program itself must not credit or
        // debit the ledger without moving tokens.
        let l = m.er.unwrap();
        let ui = rng.below(w.users.len() as u64) as usize;
        let u = w.users[ui];
        for k in [w.vault, w.mint, w.user_tok[ui], w.auth] {
            mirror(&w.base, &mut w.er, &k);
        }
        let deposit = rng.pct(50);
        let (mut metas, data) = if deposit {
            let mut slots = owned_slots(&l, &u);
            slots.extend(free_slots(&l));
            let slot = if slots.is_empty() { 0 } else { rng.pick(&slots) };
            (w.deposit_metas(u, w.user_tok[ui]), amt_data(1, slot as u8, 1))
        } else {
            let mine: Vec<usize> = owned_slots(&l, &u).into_iter().filter(|&i| l[i].1 > 0).collect();
            let slot = if mine.is_empty() { 0 } else { rng.pick(&mine) };
            (w.withdraw_metas(u, w.user_tok[ui]), amt_data(2, slot as u8, 1))
        };
        metas[2].is_writable = false;
        metas[3].is_writable = false;
        let res = w.er_send(&er_payer, &[vix(metas, data)]);
        expect_rej(res, None, &format!("{ctx}: ER {} with read-only token accounts", if deposit { "deposit" } else { "withdraw" }));
        return ("er-custody-readonly", false);
    }
    if roll < 62 {
        // Base-layer custody ops while delegated.
        let ui = rng.below(w.users.len() as u64) as usize;
        let u = w.users[ui];
        let (ix, name) = match rng.below(3) {
            0 => (vix(w.deposit_metas(u, w.user_tok[ui]), amt_data(1, rng.below(16) as u8, 1)), "base deposit while delegated"),
            1 => {
                let slot = valid_withdraw(rng, w, &m.base).map(|v| v.1).unwrap_or(0);
                let owner = m.base[slot].0;
                let tok = w.users.iter().position(|x| *x == owner).map(|i| w.user_tok[i]).unwrap_or(w.user_tok[ui]);
                let user = if free(&owner) { u } else { owner };
                (vix(w.withdraw_metas(user, tok), amt_data(2, slot as u8, 1)), "base withdraw while delegated")
            }
            _ => (vix(w.transfer_metas(u), transfer_data(0, 1, 1)), "base transfer while delegated"),
        };
        expect_rej(w.base_send(&[ix]), Some(IllegalOwner), &format!("{ctx}: {name}"));
        return ("base-op-while-delegated", false);
    }
    if roll < 67 {
        return donate(rng, w, m, ctx);
    }
    if roll < 72 {
        let payer = w.base_payers[rng.below(3) as usize].insecure_clone();
        let res = if rng.pct(50) {
            attempt(&mut w.base, &payer, &[delegate_ix(payer.pubkey(), w.state, &[])], None)
        } else {
            w.init()
        };
        expect_rej(res, None, &format!("{ctx}: re-delegate / re-init while delegated"));
        return ("redelegate-or-init", false);
    }
    if roll < 77 {
        // Forged undelegate callback while delegated: buffer forged as signer but not the delegation
        // program's PDA.
        let buffer = pda(&[b"undelegate-buffer", w.state.as_ref()], &DLP_ID).0;
        let fake = rng.addr();
        let buf = if rng.pct(50) { fake } else { buffer };
        let ix = Instruction::new_with_bytes(
            VAULT_ID,
            &oracle::callback_data(&[b"state".to_vec(), w.mint.as_ref().to_vec(), w.validator.pubkey().as_ref().to_vec()]),
            vec![wr(w.state), ws(buf), ws(w.relayer.pubkey()), r(SYSTEM_ID)],
        );
        expect_rej(w.base_send(&[ix]), None, &format!("{ctx}: forged undelegate callback"));
        return ("forged-callback", false);
    }
    // Commit (no undelegate) or commit + undelegate by a random ER payer, then settle on base.
    let undelegate = roll >= 90;
    take_intents();
    let ix = commit_ix(er_payer.pubkey(), w.state, undelegate);
    expect_ok(attempt(&mut w.er, &er_payer, &[ix], Some(&delegated)), &format!("{ctx}: commit (undelegate={undelegate})"));
    let intents = take_intents();
    assert_eq!(intents.len(), 1, "{ctx}: one intent");
    assert_eq!(intents[0].data, oracle::intent_data(1, undelegate), "{ctx}: intent data");
    assert!(intents[0].accounts.contains(&(w.state, false, true)), "{ctx}: state writable in intent");
    let er_acc = w.er.get_account(&w.state).unwrap();
    m.commit_id += 1;
    let res = w.validator.settle(&mut w.base, &w.state, &VAULT_ID, er_acc.data.clone(), er_acc.lamports, m.commit_id, undelegate, &m.delegator);
    if let Err(f) = &res {
        panic!("{ctx}: settle failed {:?}\n{}", f.err, f.meta.logs.join("\n"));
    }
    m.base = m.er.unwrap();
    if undelegate {
        m.delegated = false;
        m.er = None;
        let acc = w.base.get_account(&w.state).unwrap();
        assert_eq!(acc.data, er_acc.data, "{ctx}: undelegated state equals committed ER state");
        return ("commit+undelegate", true);
    }
    ("commit", true)
}

#[test]
fn random_seed_1() {
    random_run(1, 300);
}

#[test]
fn random_seed_2() {
    random_run(0xDEAD_BEEF, 300);
}

#[test]
fn random_seed_3() {
    random_run(0x5EED_0003, 300);
}

#[test]
fn random_seed_4() {
    random_run(42, 400);
}

// ---------------------------------------------------------------------------------------------
// Targeted hostile tests
// ---------------------------------------------------------------------------------------------

/// A world with the vault initialized and `n` users who each deposited 100 into slot `i`.
fn funded_world(seed: u64) -> (World, Model) {
    let mut rng = Rng(seed);
    let (mut w, mut m) = World::new(&mut rng, 3, 0);
    for i in 0..w.users.len() {
        let (u, t) = (w.users[i], w.user_tok[i]);
        put(&mut w.base, t, TOKEN_ID, token_bytes(&w.mint, &u, 10_000, None, 1, None));
        m.tokens.insert(t, 10_000);
    }
    expect_ok(w.init(), "init");
    m.initialized = true;
    for i in 0..w.users.len() {
        let amount = 100;
        let bal = m.tokens[&w.user_tok[i]];
        assert!(bal >= amount);
        let ix = vix(w.deposit_metas(w.users[i], w.user_tok[i]), amt_data(1, i as u8, amount));
        expect_ok(w.base_send(&[ix]), "seed deposit");
        m.base[i] = (w.users[i], amount);
        *m.tokens.get_mut(&w.user_tok[i]).unwrap() -= amount;
        *m.tokens.get_mut(&w.vault).unwrap() += amount;
    }
    w.check(&m, "funded world");
    (w, m)
}

#[test]
fn init_rejects_every_bad_vault() {
    let mut rng = Rng(7);
    let (mut w, mut m) = World::new(&mut rng, 2, 0);
    for (name, key, want) in w.bad_vaults.clone() {
        let ix = vix(init_metas(w.relayer.pubkey(), w.state, w.mint, key), w.init_data());
        expect_rej(w.base_send(&[ix]), want, &format!("init with {name}"));
        w.check(&m, name);
    }
    expect_ok(w.init(), "valid init");
    m.initialized = true;
    w.check(&m, "after init");
    expect_rej(w.init(), Some(InstructionError::AccountAlreadyInitialized), "re-init");
}

#[test]
fn init_rejects_bad_mints_states_and_accounts() {
    use InstructionError::*;
    let mut rng = Rng(8);
    let (mut w, m) = World::new(&mut rng, 1, 0);
    let payer = w.relayer.pubkey();

    // Token-2022 mint with a matching (Token-2022) vault owned by its authority PDA.
    let m22 = rng.addr();
    put(&mut w.base, m22, TOKEN_2022_ID, mint_bytes(6, true, None));
    let (s22, _) = state_of(&m22, &w.validator.pubkey());
    let (a22, _) = auth_of(&s22);
    let v22 = rng.addr();
    put(&mut w.base, v22, TOKEN_2022_ID, token_bytes(&m22, &a22, 0, None, 1, None));
    expect_rej(w.base_send(&[vix(init_metas(payer, s22, m22, v22), w.init_data())]), Some(IllegalOwner), "Token-2022 mint + vault");
    // Token-2022 mint with a classic vault.
    let v22c = rng.addr();
    put(&mut w.base, v22c, TOKEN_ID, token_bytes(&m22, &a22, 0, None, 1, None));
    expect_rej(w.base_send(&[vix(init_metas(payer, s22, m22, v22c), w.init_data())]), Some(IllegalOwner), "Token-2022 mint");

    // Uninitialized classic mint.
    let mu = rng.addr();
    put(&mut w.base, mu, TOKEN_ID, mint_bytes(6, false, None));
    let (su, _) = state_of(&mu, &w.validator.pubkey());
    let vu = rng.addr();
    put(&mut w.base, vu, TOKEN_ID, token_bytes(&mu, &auth_of(&su).0, 0, None, 1, None));
    expect_rej(w.base_send(&[vix(init_metas(payer, su, mu, vu), w.init_data())]), Some(InvalidAccountData), "uninitialized mint");

    // A token account passed as the mint.
    let fake_mint = w.attacker_tok;
    let (sf, _) = state_of(&fake_mint, &w.validator.pubkey());
    let vf = rng.addr();
    put(&mut w.base, vf, TOKEN_ID, token_bytes(&fake_mint, &auth_of(&sf).0, 0, None, 1, None));
    expect_rej(w.base_send(&[vix(init_metas(payer, sf, fake_mint, vf), w.init_data())]), Some(InvalidAccountData), "token account as mint");

    // Mint owned by a random program with a valid mint layout.
    let mx = rng.addr();
    put(&mut w.base, mx, MEMO_ID, mint_bytes(6, true, None));
    let (sx, _) = state_of(&mx, &w.validator.pubkey());
    let vx = rng.addr();
    put(&mut w.base, vx, TOKEN_ID, token_bytes(&mx, &auth_of(&sx).0, 0, None, 1, None));
    expect_rej(w.base_send(&[vix(init_metas(payer, sx, mx, vx), w.init_data())]), None, "mint owned by another program");

    // Vault whose token owner is the state PDA instead of the authority PDA.
    let vs = rng.addr();
    put(&mut w.base, vs, TOKEN_ID, token_bytes(&w.mint, &w.state, 0, None, 1, None));
    expect_rej(w.base_send(&[vix(init_metas(payer, w.state, w.mint, vs), w.init_data())]), None, "vault owned by state PDA");

    // Non-canonical states and wrong system program.
    expect_rej(w.base_send(&[vix(init_metas(payer, state_of(&w.mint_b, &w.validator.pubkey()).0, w.mint, w.vault), w.init_data())]), Some(InvalidSeeds), "state of other mint");
    let mut metas = init_metas(payer, w.state, w.mint, w.vault);
    metas[4] = r(MEMO_ID);
    expect_rej(w.base_send(&[vix(metas, w.init_data())]), None, "fake system program");
    // Duplicates.
    expect_rej(w.base_send(&[vix(init_metas(payer, w.state, w.mint, w.state), w.init_data())]), Some(InvalidAccountData), "vault = state");
    expect_rej(w.base_send(&[vix(init_metas(payer, w.state, w.vault, w.vault), w.init_data())]), Some(InvalidAccountData), "mint = vault");
    // Missing accounts / bad data.
    let mut metas = init_metas(payer, w.state, w.mint, w.vault);
    metas.truncate(4);
    expect_rej(w.base_send(&[vix(metas, w.init_data())]), Some(NotEnoughAccountKeys), "missing system program");
    expect_rej(w.base_send(&[vix(init_metas(payer, w.state, w.mint, w.vault), vec![])]), Some(InvalidInstructionData), "empty data");
    expect_rej(w.base_send(&[vix(init_metas(payer, w.state, w.mint, w.vault), vec![7])]), Some(InvalidInstructionData), "unknown opcode 7");
    expect_rej(w.base_send(&[vix(init_metas(payer, w.state, w.mint, w.vault), vec![0xff])]), Some(InvalidInstructionData), "unknown opcode 255");
    // Validator argument: short data and the all-zero key.
    for len in [1usize, 2, 17, 32] {
        let mut d = w.init_data();
        d.truncate(len);
        expect_rej(w.base_send(&[vix(init_metas(payer, w.state, w.mint, w.vault), d)]), Some(InvalidInstructionData), &format!("init data {len} bytes"));
    }
    expect_rej(
        w.base_send(&[vix(init_metas(payer, w.state, w.mint, w.vault), init_data(&Address::default()))]),
        Some(InvalidArgument),
        "init zero validator",
    );
    // Non-signer payer.
    let mut metas = init_metas(payer, w.state, w.mint, w.vault);
    metas[0].is_signer = false;
    let other = funded(&mut w.base);
    let data = w.init_data();
    expect_rej(attempt(&mut w.base, &other, &[vix(metas, data)], None), None, "non-signer payer");
    w.check(&m, "after hostile inits");
}

#[test]
fn init_with_prefunded_state_and_preloaded_vault() {
    let mut rng = Rng(9);
    let (mut w, mut m) = World::new(&mut rng, 2, 500);
    let ix = system_transfer(w.relayer.pubkey(), w.state, 1_000_000);
    expect_ok(w.base_send(&[ix]), "prefund");
    expect_ok(w.init(), "init with prefunded state");
    m.initialized = true;
    w.check(&m, "after init");
    // 500 pre-existing tokens are a donation: nobody can withdraw them.
    for (i, u) in w.users.clone().into_iter().enumerate() {
        for slot in 0..SLOTS {
            let ix = vix(w.withdraw_metas(u, w.user_tok[i]), amt_data(2, slot as u8, 1));
            expect_rej(w.base_send(&[ix]), Some(InstructionError::MissingRequiredSignature), "withdraw preloaded tokens");
        }
    }
    w.check(&m, "end");
}

#[test]
fn deposit_hostile_cases() {
    use InstructionError::*;
    let (mut w, mut m) = funded_world(11);
    let (u0, t0) = (w.users[0], w.user_tok[0]);
    let base_metas = w.deposit_metas(u0, t0);
    let t22 = Address::new_from_array([0x22; 32]);
    put(&mut w.base, t22, TOKEN_2022_ID, token_bytes(&w.mint, &u0, 1_000, None, 1, None));
    let cases: Vec<(&str, Vec<AccountMeta>, Vec<u8>, Option<InstructionError>)> = vec![
        ("wrong mint", { let mut v = base_metas.clone(); v[4] = r(w.mint_b); v }, amt_data(1, 0, 5), Some(InvalidAccountData)),
        ("attacker token account as vault", { let mut v = base_metas.clone(); v[3] = wr(w.attacker_tok); v }, amt_data(1, 0, 5), Some(InvalidAccountData)),
        ("shadow auth-owned account as vault", { let mut v = base_metas.clone(); v[3] = wr(w.shadow); v }, amt_data(1, 0, 5), Some(InvalidAccountData)),
        ("Token-2022 program", { let mut v = base_metas.clone(); v[5] = r(TOKEN_2022_ID); v }, amt_data(1, 0, 5), Some(IncorrectProgramId)),
        ("fake token program (memo)", { let mut v = base_metas.clone(); v[5] = r(MEMO_ID); v }, amt_data(1, 0, 5), Some(IncorrectProgramId)),
        ("fake token program (vault program)", { let mut v = base_metas.clone(); v[5] = r(VAULT_ID); v }, amt_data(1, 0, 5), Some(IncorrectProgramId)),
        ("fake token program (system)", { let mut v = base_metas.clone(); v[5] = r(SYSTEM_ID); v }, amt_data(1, 0, 5), Some(IncorrectProgramId)),
        ("non-signer", { let mut v = base_metas.clone(); v[0].is_signer = false; v }, amt_data(1, 0, 5), Some(MissingRequiredSignature)),
        ("zero amount", base_metas.clone(), amt_data(1, 0, 0), Some(InvalidArgument)),
        ("slot 16", base_metas.clone(), amt_data(1, 16, 5), Some(InvalidArgument)),
        ("slot 255", base_metas.clone(), amt_data(1, 255, 5), Some(InvalidArgument)),
        ("slot of another user", base_metas.clone(), amt_data(1, 1, 5), Some(MissingRequiredSignature)),
        ("user_token = vault", { let mut v = base_metas.clone(); v[2] = wr(w.vault); v }, amt_data(1, 0, 5), Some(InvalidAccountData)),
        ("vault = user_token", { let mut v = base_metas.clone(); v[3] = wr(t0); v }, amt_data(1, 0, 5), Some(InvalidAccountData)),
        ("user = user_token", { let mut v = base_metas.clone(); v[0] = s(t0); v }, amt_data(1, 0, 5), Some(InvalidAccountData)),
        ("mint = state", { let mut v = base_metas.clone(); v[4] = r(w.state); v }, amt_data(1, 0, 5), Some(InvalidAccountData)),
        ("victim's token account", { let mut v = base_metas.clone(); v[2] = wr(w.user_tok[1]); v }, amt_data(1, 0, 5), None),
        ("token account of other mint", { let mut v = base_metas.clone(); v[2] = wr(w.user_tok_b[0]); v }, amt_data(1, 0, 5), None),
        ("more than token balance", base_metas.clone(), amt_data(1, 0, m.tokens[&t0] + 1), None),
        ("u64::MAX", base_metas.clone(), amt_data(1, 0, u64::MAX), None),
        ("Token-2022 user token account", { let mut v = base_metas.clone(); v[2] = wr(t22); v }, amt_data(1, 0, 5), None),
        ("state read-only", { let mut v = base_metas.clone(); v[1] = r(w.state); v }, amt_data(1, 0, 5), Some(InvalidAccountData)),
        ("vault read-only", { let mut v = base_metas.clone(); v[3] = r(w.vault); v }, amt_data(1, 0, 5), None),
        ("short data", base_metas.clone(), amt_data(1, 0, 5)[..9].to_vec(), Some(InvalidInstructionData)),
        ("missing account", base_metas[..5].to_vec(), amt_data(1, 0, 5), Some(NotEnoughAccountKeys)),
    ];
    for (name, metas, data, want) in cases {
        expect_rej(w.base_send(&[vix(metas, data)]), want, &format!("deposit: {name}"));
        w.check(&m, name);
    }

    // Cross-vault: a second vault for mint B, its state passed with vault A.
    let (sb, _) = state_of(&w.mint_b, &w.validator.pubkey());
    let (ab, _) = auth_of(&sb);
    let vb = Address::new_from_array([0xb7; 32]);
    put(&mut w.base, vb, TOKEN_ID, token_bytes(&w.mint_b, &ab, 0, None, 1, None));
    expect_ok(w.base_send(&[vix(init_metas(w.relayer.pubkey(), sb, w.mint_b, vb), w.init_data())]), "init vault B");
    let mut metas = w.deposit_metas(u0, t0);
    metas[1] = wr(sb);
    expect_rej(w.base_send(&[vix(metas, amt_data(1, 0, 5))]), Some(InvalidAccountData), "deposit mint-A tokens into state B");
    w.check(&m, "cross vault");

    // Positive control: a token account delegated to the depositing user.
    let owner = Address::new_from_array([0xc1; 32]);
    let delegated_tok = Address::new_from_array([0xc2; 32]);
    put(&mut w.base, delegated_tok, TOKEN_ID, token_bytes(&w.mint, &owner, 50, Some((u0, 30)), 1, None));
    m.tokens.insert(delegated_tok, 50);
    let mut metas = w.deposit_metas(u0, delegated_tok);
    metas[2] = wr(delegated_tok);
    expect_rej(w.base_send(&[vix(metas.clone(), amt_data(1, 0, 31))]), None, "deposit beyond delegated amount");
    expect_ok(w.base_send(&[vix(metas, amt_data(1, 0, 30))]), "deposit from delegated token account");
    m.base[0].1 += 30;
    *m.tokens.get_mut(&delegated_tok).unwrap() -= 30;
    *m.tokens.get_mut(&w.vault).unwrap() += 30;
    w.check(&m, "after delegated deposit");
}

#[test]
fn withdraw_hostile_cases() {
    use InstructionError::*;
    let (mut w, mut m) = funded_world(12);
    let (u0, t0) = (w.users[0], w.user_tok[0]);
    let base_metas = w.withdraw_metas(u0, t0);
    let t22 = Address::new_from_array([0x22; 32]);
    put(&mut w.base, t22, TOKEN_2022_ID, token_bytes(&w.mint, &u0, 0, None, 1, None));
    let cases: Vec<(&str, Vec<AccountMeta>, Vec<u8>, Option<InstructionError>)> = vec![
        ("more than balance", base_metas.clone(), amt_data(2, 0, 101), Some(InsufficientFunds)),
        ("u64::MAX", base_metas.clone(), amt_data(2, 0, u64::MAX), Some(InsufficientFunds)),
        ("other user's slot", base_metas.clone(), amt_data(2, 1, 1), Some(MissingRequiredSignature)),
        ("attacker takes slot 0", w.withdraw_metas(w.attacker, w.attacker_tok), amt_data(2, 0, 1), Some(MissingRequiredSignature)),
        ("free slot", base_metas.clone(), amt_data(2, 9, 1), Some(MissingRequiredSignature)),
        ("destination = vault", { let mut v = base_metas.clone(); v[2] = wr(w.vault); v }, amt_data(2, 0, 5), Some(InvalidAccountData)),
        ("destination = state", { let mut v = base_metas.clone(); v[2] = wr(w.state); v }, amt_data(2, 0, 5), Some(InvalidAccountData)),
        ("vault authority = vault", { let mut v = base_metas.clone(); v[6] = r(w.vault); v }, amt_data(2, 0, 5), Some(InvalidAccountData)),
        ("attacker token account as vault", { let mut v = base_metas.clone(); v[3] = wr(w.attacker_tok); v }, amt_data(2, 0, 5), Some(InvalidAccountData)),
        ("shadow auth-owned account as vault", { let mut v = base_metas.clone(); v[3] = wr(w.shadow); v }, amt_data(2, 0, 5), Some(InvalidAccountData)),
        ("wrong mint", { let mut v = base_metas.clone(); v[4] = r(w.mint_b); v }, amt_data(2, 0, 5), Some(InvalidAccountData)),
        ("Token-2022 program", { let mut v = base_metas.clone(); v[5] = r(TOKEN_2022_ID); v }, amt_data(2, 0, 5), Some(IncorrectProgramId)),
        ("fake token program", { let mut v = base_metas.clone(); v[5] = r(MEMO_ID); v }, amt_data(2, 0, 5), Some(IncorrectProgramId)),
        ("attacker as vault authority", { let mut v = base_metas.clone(); v[6] = r(w.attacker); v }, amt_data(2, 0, 5), None),
        ("other vault's authority", { let mut v = base_metas.clone(); v[6] = r(auth_of(&state_of(&w.mint_b, &w.validator.pubkey()).0).0); v }, amt_data(2, 0, 5), None),
        ("non-signer", { let mut v = base_metas.clone(); v[0].is_signer = false; v }, amt_data(2, 0, 5), Some(MissingRequiredSignature)),
        ("zero", base_metas.clone(), amt_data(2, 0, 0), Some(InvalidArgument)),
        ("slot 16", base_metas.clone(), amt_data(2, 16, 5), Some(InvalidArgument)),
        ("destination of other mint", { let mut v = base_metas.clone(); v[2] = wr(w.user_tok_b[0]); v }, amt_data(2, 0, 5), None),
        ("Token-2022 destination", { let mut v = base_metas.clone(); v[2] = wr(t22); v }, amt_data(2, 0, 5), None),
        ("destination = vault authority", { let mut v = base_metas.clone(); v[2] = wr(w.auth); v }, amt_data(2, 0, 5), Some(InvalidAccountData)),
        ("state read-only", { let mut v = base_metas.clone(); v[1] = r(w.state); v }, amt_data(2, 0, 5), Some(InvalidAccountData)),
        ("vault read-only", { let mut v = base_metas.clone(); v[3] = r(w.vault); v }, amt_data(2, 0, 5), None),
        ("short data", base_metas.clone(), vec![2, 0], Some(InvalidInstructionData)),
        ("missing authority", base_metas[..6].to_vec(), amt_data(2, 0, 5), Some(NotEnoughAccountKeys)),
    ];
    for (name, metas, data, want) in cases {
        expect_rej(w.base_send(&[vix(metas, data)]), want, &format!("withdraw: {name}"));
        w.check(&m, name);
    }

    // Two withdrawals in one transaction that together exceed the balance.
    let ix = vix(base_metas.clone(), amt_data(2, 0, 60));
    expect_rej(w.base_send(&[ix.clone(), ix]), Some(InsufficientFunds), "double withdraw in one tx");
    w.check(&m, "double withdraw");

    // Cross-vault theft: attacker opens vault B (mint B), deposits, then withdraws with state B
    // against vault A / mint A.
    let (sb, _) = state_of(&w.mint_b, &w.validator.pubkey());
    let (ab, _) = auth_of(&sb);
    let vb = Address::new_from_array([0xb7; 32]);
    put(&mut w.base, vb, TOKEN_ID, token_bytes(&w.mint_b, &ab, 0, None, 1, None));
    expect_ok(w.base_send(&[vix(init_metas(w.relayer.pubkey(), sb, w.mint_b, vb), w.init_data())]), "init vault B");
    let thief = w.users[2];
    let dep = vix(
        vec![s(thief), wr(sb), wr(w.user_tok_b[2]), wr(vb), r(w.mint_b), r(TOKEN_ID)],
        amt_data(1, 0, 500),
    );
    expect_ok(w.base_send(&[dep]), "deposit into vault B");
    *m.tokens.get_mut(&w.user_tok_b[2]).unwrap() -= 500;
    m.tokens.insert(vb, 500);
    for (vault, mint, auth, name) in [
        (w.vault, w.mint, w.auth, "state B + vault A + mint A + auth A"),
        (w.vault, w.mint, ab, "state B + vault A + mint A + auth B"),
        (w.vault, w.mint_b, ab, "state B + vault A + mint B + auth B"),
    ] {
        let ix = vix(vec![s(thief), wr(sb), wr(w.user_tok[2]), wr(vault), r(mint), r(TOKEN_ID), r(auth)], amt_data(2, 0, 50));
        expect_rej(w.base_send(&[ix]), None, name);
        w.check(&m, name);
    }

    // Valid withdraw to a third party's token account still works and balances stay exact.
    expect_ok(w.base_send(&[vix(w.withdraw_metas(u0, w.attacker_tok), amt_data(2, 0, 100))]), "withdraw all to another account");
    m.base[0].1 = 0;
    *m.tokens.get_mut(&w.attacker_tok).unwrap() += 100;
    *m.tokens.get_mut(&w.vault).unwrap() -= 100;
    w.check(&m, "after full withdraw");
    expect_rej(w.base_send(&[vix(base_metas, amt_data(2, 0, 1))]), Some(InsufficientFunds), "withdraw after draining");
    w.check(&m, "end");
}

#[test]
fn transfer_hostile_cases() {
    use InstructionError::*;
    let (mut w, mut m) = funded_world(13);
    let u0 = w.users[0];
    let cases: Vec<(&str, Vec<AccountMeta>, Vec<u8>, Option<InstructionError>)> = vec![
        ("from other's slot", w.transfer_metas(u0), transfer_data(1, 0, 1), Some(MissingRequiredSignature)),
        ("to free slot", w.transfer_metas(u0), transfer_data(0, 5, 1), Some(InvalidArgument)),
        ("to self", w.transfer_metas(u0), transfer_data(0, 0, 1), Some(InvalidArgument)),
        ("more than balance", w.transfer_metas(u0), transfer_data(0, 1, 101), Some(InsufficientFunds)),
        ("zero", w.transfer_metas(u0), transfer_data(0, 1, 0), Some(InvalidArgument)),
        ("to slot 16", w.transfer_metas(u0), transfer_data(0, 16, 1), Some(InvalidArgument)),
        ("from slot 200", w.transfer_metas(u0), transfer_data(200, 1, 1), Some(InvalidArgument)),
        ("non-signer", { let mut v = w.transfer_metas(u0); v[0].is_signer = false; v }, transfer_data(0, 1, 1), Some(MissingRequiredSignature)),
        ("state read-only", { let mut v = w.transfer_metas(u0); v[1] = r(w.state); v }, transfer_data(0, 1, 1), Some(InvalidAccountData)),
        ("user = state", vec![s(w.state), wr(w.state)], transfer_data(0, 1, 1), Some(InvalidAccountData)),
        ("short data", w.transfer_metas(u0), transfer_data(0, 1, 1)[..10].to_vec(), Some(InvalidInstructionData)),
    ];
    for (name, metas, data, want) in cases {
        expect_rej(w.base_send(&[vix(metas, data)]), want, &format!("transfer: {name}"));
        w.check(&m, name);
    }
    expect_ok(w.base_send(&[vix(w.transfer_metas(u0), transfer_data(0, 1, 40))]), "valid transfer");
    apply_transfer(&mut m.base, 0, 1, 40);
    w.check(&m, "after transfer");
    // Recipient withdraws what it received; sender cannot withdraw more than what is left.
    let u1 = w.users[1];
    expect_ok(w.base_send(&[vix(w.withdraw_metas(u1, w.user_tok[1]), amt_data(2, 1, 140))]), "recipient withdraws");
    m.base[1].1 -= 140;
    *m.tokens.get_mut(&w.user_tok[1]).unwrap() += 140;
    *m.tokens.get_mut(&w.vault).unwrap() -= 140;
    expect_rej(w.base_send(&[vix(w.withdraw_metas(u0, w.user_tok[0]), amt_data(2, 0, 61))]), Some(InsufficientFunds), "sender over-withdraws");
    w.check(&m, "end");
}

#[test]
fn donations_are_never_withdrawable() {
    let (mut w, mut m) = funded_world(14);
    let mut rng = Rng(14);
    for _ in 0..5 {
        donate(&mut rng, &mut w, &mut m, "donation");
        w.check(&m, "after donation");
    }
    assert!(m.donations > 0);
    let vault_amt = m.tokens[&w.vault];
    assert!(vault_amt > sum(&m.base) as u64);
    // Every user withdraws exactly its balance; then nothing more comes out.
    for i in 0..w.users.len() {
        let (u, t) = (w.users[i], w.user_tok[i]);
        expect_ok(w.base_send(&[vix(w.withdraw_metas(u, t), amt_data(2, i as u8, 100))]), "withdraw own");
        m.base[i].1 = 0;
        *m.tokens.get_mut(&t).unwrap() += 100;
        *m.tokens.get_mut(&w.vault).unwrap() -= 100;
        expect_rej(w.base_send(&[vix(w.withdraw_metas(u, t), amt_data(2, i as u8, 1))]), Some(InstructionError::InsufficientFunds), "withdraw donation");
        w.check(&m, "after withdraw");
    }
    assert_eq!(m.tokens[&w.vault], m.donations);
}

#[test]
fn delegated_state_blocks_custody_on_base_and_er() {
    use InstructionError::*;
    let (mut w, mut m) = funded_world(15);
    let payer = w.base_payers[0].insecure_clone();
    // Any signing payer may delegate.
    expect_ok(attempt(&mut w.base, &payer, &[delegate_ix(payer.pubkey(), w.state, &[])], None), "delegate");
    m.delegated = true;
    m.delegator = payer.pubkey();
    clone_account(&w.base, &mut w.er, &w.state, &VAULT_ID);
    m.er = Some(m.base);
    w.check(&m, "delegated");

    let (u0, t0) = (w.users[0], w.user_tok[0]);
    expect_rej(w.base_send(&[vix(w.deposit_metas(u0, t0), amt_data(1, 0, 5))]), Some(IllegalOwner), "base deposit while delegated");
    expect_rej(w.base_send(&[vix(w.withdraw_metas(u0, t0), amt_data(2, 0, 5))]), Some(IllegalOwner), "base withdraw while delegated");
    expect_rej(w.base_send(&[vix(w.transfer_metas(u0), transfer_data(0, 1, 5))]), Some(IllegalOwner), "base transfer while delegated");
    expect_rej(w.init(), None, "init while delegated");
    expect_rej(attempt(&mut w.base, &payer, &[delegate_ix(payer.pubkey(), w.state, &[])], None), None, "delegate twice");
    w.check(&m, "base hostile while delegated");

    // ER: custody ops with writable vault are stopped by the ER; with read-only token accounts the
    // program must still not touch the ledger.
    let er_payer = w.er_payers[0].insecure_clone();
    let d = [w.state];
    expect_rej(w.er_send(&er_payer, &[vix(w.deposit_metas(u0, t0), amt_data(1, 0, 5))]), None, "ER deposit");
    expect_rej(w.er_send(&er_payer, &[vix(w.withdraw_metas(u0, t0), amt_data(2, 0, 5))]), None, "ER withdraw");
    for k in [w.vault, w.mint, t0, w.auth] {
        mirror(&w.base, &mut w.er, &k);
    }
    for (name, mut metas, data) in [
        ("ER deposit read-only accounts", w.deposit_metas(u0, t0), amt_data(1, 0, 5)),
        ("ER withdraw read-only accounts", w.withdraw_metas(u0, t0), amt_data(2, 0, 5)),
    ] {
        metas[2].is_writable = false;
        metas[3].is_writable = false;
        expect_rej(w.er_send(&er_payer, &[vix(metas, data)]), None, name);
    }
    w.check(&m, "ER hostile");

    // ER transfers work; hostile ones fail.
    expect_ok(w.er_send(&er_payer, &[vix(w.transfer_metas(u0), transfer_data(0, 2, 70))]), "ER transfer");
    apply_transfer(m.er.as_mut().unwrap(), 0, 2, 70);
    expect_rej(w.er_send(&er_payer, &[vix(w.transfer_metas(w.attacker), transfer_data(1, 0, 1))]), Some(MissingRequiredSignature), "ER steal");
    expect_rej(w.er_send(&er_payer, &[vix(w.transfer_metas(u0), transfer_data(0, 2, 31))]), Some(InsufficientFunds), "ER overdraw");
    w.check(&m, "ER transfers");

    // Commit only: base sees the new ledger but stays delegated, so stale/new state can't be used.
    take_intents();
    expect_ok(attempt(&mut w.er, &er_payer, &[commit_ix(er_payer.pubkey(), w.state, false)], Some(&d)), "commit");
    let er_acc = w.er.get_account(&w.state).unwrap();
    expect_ok(
        w.validator.settle(&mut w.base, &w.state, &VAULT_ID, er_acc.data.clone(), er_acc.lamports, 1, false, &m.delegator).map(|_| ()).map_err(|f| f.err),
        "settle commit",
    );
    m.base = m.er.unwrap();
    w.check(&m, "committed");
    expect_rej(w.base_send(&[vix(w.withdraw_metas(w.users[2], w.user_tok[2]), amt_data(2, 2, 170))]), Some(IllegalOwner), "withdraw committed-but-delegated");

    // Commit + undelegate by a different payer.
    let er_payer2 = w.er_payers[1].insecure_clone();
    expect_ok(attempt(&mut w.er, &er_payer2, &[commit_ix(er_payer2.pubkey(), w.state, true)], Some(&d)), "commit+undelegate");
    let er_acc = w.er.get_account(&w.state).unwrap();
    expect_ok(
        w.validator.settle(&mut w.base, &w.state, &VAULT_ID, er_acc.data.clone(), er_acc.lamports, 2, true, &m.delegator).map(|_| ()).map_err(|f| f.err),
        "settle undelegate",
    );
    m.delegated = false;
    m.er = None;
    w.check(&m, "undelegated");

    // The ER ledger now governs withdrawals.
    expect_rej(w.base_send(&[vix(w.withdraw_metas(u0, t0), amt_data(2, 0, 31))]), Some(InsufficientFunds), "u0 over-withdraw after ER");
    let (u2, t2) = (w.users[2], w.user_tok[2]);
    expect_ok(w.base_send(&[vix(w.withdraw_metas(u2, t2), amt_data(2, 2, 170))]), "u2 withdraws ER credit");
    m.base[2].1 -= 170;
    *m.tokens.get_mut(&t2).unwrap() += 170;
    *m.tokens.get_mut(&w.vault).unwrap() -= 170;
    w.check(&m, "end");
}

#[test]
fn forged_undelegate_callbacks_rejected() {
    let (mut w, m) = funded_world(16);
    let seeds = vec![b"state".to_vec(), w.mint.as_ref().to_vec(), w.validator.pubkey().as_ref().to_vec()];
    let real_buffer = pda(&[b"undelegate-buffer", w.state.as_ref()], &DLP_ID).0;
    // Attacker-controlled "buffer" holding a ledger that credits the attacker.
    let fake_buffer = Address::new_from_array([0xfb; 32]);
    let mut forged = w.base.get_account(&w.state).unwrap().data;
    forged[72..104].copy_from_slice(w.attacker.as_ref());
    forged[104..112].copy_from_slice(&1_000_000u64.to_le_bytes());
    put(&mut w.base, fake_buffer, DLP_ID, forged.clone());
    let fake_owned = Address::new_from_array([0xfc; 32]);
    put(&mut w.base, fake_owned, VAULT_ID, forged);
    for (name, buf) in [("real buffer key, not signed by dlp", real_buffer), ("dlp-owned non-canonical buffer", fake_buffer), ("program-owned buffer", fake_owned)] {
        let ix = Instruction::new_with_bytes(
            VAULT_ID,
            &oracle::callback_data(&seeds),
            vec![wr(w.state), ws(buf), ws(w.relayer.pubkey()), r(SYSTEM_ID)],
        );
        expect_rej(w.base_send(&[ix]), None, name);
        w.check(&m, name);
    }
}

#[test]
fn delegate_requires_signer_and_canonical_accounts() {
    let (mut w, m) = funded_world(17);
    let payer = w.base_payers[0].insecure_clone();
    // Non-signer payer (fee payer is someone else).
    let mut ix = delegate_ix(payer.pubkey(), w.state, &[]);
    ix.accounts[0].is_signer = false;
    expect_rej(w.base_send(&[ix]), None, "delegate non-signer payer");
    // Wrong buffer.
    let mut ix = delegate_ix(payer.pubkey(), w.state, &[]);
    ix.accounts[3] = wr(Address::new_from_array([0xaa; 32]));
    expect_rej(attempt(&mut w.base, &payer, &[ix], None), None, "delegate wrong buffer");
    // Delegating the vault token account or the authority instead of the state.
    for target in [w.vault, w.auth] {
        let ix = delegate_ix(payer.pubkey(), target, &[]);
        expect_rej(attempt(&mut w.base, &payer, &[ix], None), None, "delegate non-state account");
    }
    // State read-only.
    let mut ix = delegate_ix(payer.pubkey(), w.state, &[]);
    ix.accounts[1].is_writable = false;
    expect_rej(attempt(&mut w.base, &payer, &[ix], None), None, "delegate read-only state");
    // Fake delegation program.
    let mut ix = delegate_ix(payer.pubkey(), w.state, &[]);
    ix.accounts[7] = r(MEMO_ID);
    expect_rej(attempt(&mut w.base, &payer, &[ix], None), None, "delegate fake dlp");
    w.check(&m, "end");
    assert_eq!(w.base.get_account(&w.vault).unwrap().owner, TOKEN_ID, "vault never delegated");
}

/// Pinned validator (spec'd counterpart of the earlier fund-lock finding): any signing payer may
/// still delegate, and may append bytes naming another validator, but the delegation record always
/// names the validator stored at Init. Another validator cannot settle; the stored one can, and
/// users withdraw afterwards.
#[test]
fn any_payer_delegates_but_only_to_the_stored_validator() {
    let (mut w, mut m) = funded_world(18);
    let griefer = w.base_payers[2].insecure_clone();
    let rogue = Validator::new(&mut w.base);
    for (name, trailing) in [
        ("no trailing bytes", vec![]),
        ("old format naming a rogue validator", pick_validator(&rogue.pubkey())),
        ("old format naming an unreachable key", pick_validator(&Address::new_from_array([0xee; 32]))),
        ("junk trailing bytes", vec![0xab; 64]),
    ] {
        let res = attempt(&mut w.base, &griefer, &[delegate_ix(griefer.pubkey(), w.state, &trailing)], None);
        expect_ok(res, &format!("delegate ({name})"));
        m.delegated = true;
        assert_eq!(record_validator(&w.base, &w.state), w.validator.pubkey(), "{name}: record names the stored validator");
        w.check(&m, name);

        // A different validator (with its own fees vault) cannot settle.
        let acc = w.base.get_account(&w.state).unwrap();
        let mut forged = acc.data.clone();
        forged[72..104].copy_from_slice(rogue.pubkey().as_ref());
        forged[104..112].copy_from_slice(&1_000_000u64.to_le_bytes());
        let res = rogue.settle(&mut w.base, &w.state, &VAULT_ID, forged.clone(), acc.lamports, 1, false, &griefer.pubkey());
        assert!(res.is_err(), "{name}: rogue validator committed");
        let res = rogue.settle(&mut w.base, &w.state, &VAULT_ID, forged, acc.lamports, 1, true, &griefer.pubkey());
        assert!(res.is_err(), "{name}: rogue validator undelegated");
        w.check(&m, &format!("{name}: after rogue settle"));
        for i in 0..w.users.len() {
            let ix = vix(w.withdraw_metas(w.users[i], w.user_tok[i]), amt_data(2, i as u8, 1));
            expect_rej(w.base_send(&[ix]), Some(InstructionError::IllegalOwner), "withdraw while delegated");
        }

        // The stored validator settles through the ER and the state comes back unchanged.
        clone_account(&w.base, &mut w.er, &w.state, &VAULT_ID);
        let er_payer = w.er_payers[0].insecure_clone();
        expect_ok(w.er_send(&er_payer, &[commit_ix(er_payer.pubkey(), w.state, true)]), "commit+undelegate");
        let er_acc = w.er.get_account(&w.state).unwrap();
        let res = w.validator.settle(&mut w.base, &w.state, &VAULT_ID, er_acc.data.clone(), er_acc.lamports, 1, true, &griefer.pubkey());
        if let Err(f) = &res {
            panic!("{name}: stored validator settle failed {:?}\n{}", f.err, f.meta.logs.join("\n"));
        }
        m.delegated = false;
        w.check(&m, &format!("{name}: undelegated"));
    }
    // Users withdraw afterwards.
    for i in 0..w.users.len() {
        let (u, t) = (w.users[i], w.user_tok[i]);
        expect_ok(w.base_send(&[vix(w.withdraw_metas(u, t), amt_data(2, i as u8, 100))]), "withdraw after undelegate");
        m.base[i].1 = 0;
        *m.tokens.get_mut(&t).unwrap() += 100;
        *m.tokens.get_mut(&w.vault).unwrap() -= 100;
        w.check(&m, "after withdraw");
    }
}
