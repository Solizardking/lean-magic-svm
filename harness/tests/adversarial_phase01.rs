//! Blind adversarial suite for phase-01 (MagicSVM ER core + MagicExamples.Counter).
//!
//! Written against the spec only (plan phase file, README access rules, the Counter header
//! instruction table and the ephemeral-rollups-sdk pinocchio reference). Harness helpers are used
//! only for plumbing (loading programs, the real delegation program's commit/finalize/undelegate
//! driver, cloning into the ER sim, draining mock Magic CPIs). Every invariant is checked here
//! against raw account bytes and reference encodings computed in this file.

use litesvm::LiteSVM;
use magic_svm_test::*;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_program_runtime::solana_sbpf::program::BuiltinFunctionDefinition;
use solana_signer::Signer;
use solana_transaction::Transaction;

// ---------------------------------------------------------------------------------------------
// Plumbing
// ---------------------------------------------------------------------------------------------

solana_program_runtime::declare_process_instruction!(NoopProgram, 0, |_ic| { Ok(()) });

/// An executable "program" that accepts every instruction: the strongest fake delegation /
/// Magic / System program (a sloppy SDK that CPIs into whatever key it is handed would succeed).
const FAKE_PROG: Address = Address::new_from_array([0xFA; 32]);
const COUNTER_SIZE: usize = 144;

/// Deterministic xorshift64* RNG (std only).
struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Self {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, pct: u64) -> bool {
        self.next() % 100 < pct
    }
    fn bytes32(&mut self) -> [u8; 32] {
        let mut b = [0u8; 32];
        for c in b.chunks_mut(8) {
            c.copy_from_slice(&self.next().to_le_bytes());
        }
        b
    }
}

/// Build, sign (real keypairs only) and send. Any other meta marked signer gets a default
/// signature, which the harness SVMs accept because sigverify is off (used to forge signers).
fn xsend(svm: &mut LiteSVM, fee: &Keypair, ixs: &[Instruction], signers: &[&Keypair]) -> (TxResult, Vec<Address>) {
    svm.expire_blockhash();
    let msg = Message::new(ixs, Some(&fee.pubkey()));
    let keys = msg.account_keys.clone();
    let mut tx = Transaction::new_unsigned(msg);
    let n_sig = msg_signers(&keys, ixs, fee);
    let mut all: Vec<&Keypair> = vec![fee];
    for s in signers {
        if n_sig.contains(&s.pubkey()) && !all.iter().any(|k| k.pubkey() == s.pubkey()) {
            all.push(s);
        }
    }
    tx.partial_sign(&all, svm.latest_blockhash());
    (svm.send_transaction(tx), keys)
}

/// Keys that the compiled message requires signatures for.
fn msg_signers(keys: &[Address], ixs: &[Instruction], fee: &Keypair) -> Vec<Address> {
    let mut v = vec![fee.pubkey()];
    for ix in ixs {
        v.extend(ix.accounts.iter().filter(|m| m.is_signer).map(|m| m.pubkey));
    }
    keys.iter().filter(|k| v.contains(k)).copied().collect()
}

fn describe(res: &TxResult) -> String {
    match res {
        Ok(m) => format!("OK logs={:?}", m.logs),
        Err(e) => format!("ERR {:?} logs={:?}", e.err, e.meta.logs),
    }
}

fn snap(svm: &LiteSVM, keys: &[Address]) -> Vec<Option<Account>> {
    keys.iter().map(|k| svm.get_account(k)).collect()
}

fn lamports(svm: &LiteSVM, k: &Address) -> u64 {
    svm.get_account(k).map_or(0, |a| a.lamports)
}

fn is_closed(a: &Option<Account>) -> bool {
    a.as_ref().is_none_or(|a| a.lamports == 0 && a.data.is_empty())
}

fn add_fakes(svm: &mut LiteSVM) {
    svm.add_builtin(FAKE_PROG, NoopProgram::register);
}

fn new_funded(svm: &mut LiteSVM, rng: &mut Rng) -> Keypair {
    let kp = Keypair::new_from_array(rng.bytes32());
    svm.airdrop(&kp.pubkey(), 100 * LAMPORTS_PER_SOL).unwrap();
    kp
}

// ---------------------------------------------------------------------------------------------
// Reference encodings (computed here, from the spec / reference crates)
// ---------------------------------------------------------------------------------------------

fn seed_refs(seeds: &[Vec<u8>]) -> Vec<&[u8]> {
    seeds.iter().map(|s| s.as_slice()).collect()
}

fn counter_addr(seeds: &[Vec<u8>]) -> (Address, u8) {
    pda(&seed_refs(seeds), &COUNTER_ID)
}
fn buffer_pda(c: &Address) -> Address {
    pda(&[b"buffer", c.as_ref()], &COUNTER_ID).0
}
fn record_pda(c: &Address) -> Address {
    pda(&[b"delegation", c.as_ref()], &DLP_ID).0
}
fn metadata_pda(c: &Address) -> Address {
    pda(&[b"delegation-metadata", c.as_ref()], &DLP_ID).0
}
fn ubuf_pda(c: &Address) -> Address {
    pda(&[b"undelegate-buffer", c.as_ref()], &DLP_ID).0
}

/// Counter account bytes per the header layout.
fn ref_counter_bytes(count: u64, bump: u8, seeds: &[Vec<u8>]) -> Vec<u8> {
    let mut d = vec![0u8; COUNTER_SIZE];
    d[0..8].copy_from_slice(&count.to_le_bytes());
    d[8] = bump;
    d[9] = seeds.len() as u8;
    for (i, s) in seeds.iter().enumerate().take(4) {
        d[10 + i] = s.len() as u8;
        let n = s.len().min(32);
        d[14 + 32 * i..14 + 32 * i + n].copy_from_slice(&s[..n]);
    }
    d
}

fn ref_init_data(seeds: &[Vec<u8>]) -> Vec<u8> {
    let mut d = vec![0u8; 134];
    d[1] = seeds.len() as u8;
    for (i, s) in seeds.iter().enumerate() {
        d[2 + i] = s.len() as u8;
        d[6 + 32 * i..6 + 32 * i + s.len()].copy_from_slice(s);
    }
    d
}

fn ref_delegate_ix_data(freq: u32, validator: Option<Address>) -> Vec<u8> {
    let mut d = vec![2u8];
    d.extend_from_slice(&freq.to_le_bytes());
    match validator {
        None => d.push(0),
        Some(v) => {
            d.push(1);
            d.extend_from_slice(v.as_ref());
        }
    }
    d
}

fn borsh_seeds(seeds: &[Vec<u8>]) -> Vec<u8> {
    let mut d = (seeds.len() as u32).to_le_bytes().to_vec();
    for s in seeds {
        d.extend_from_slice(&(s.len() as u32).to_le_bytes());
        d.extend_from_slice(s);
    }
    d
}

/// Delegation program `Delegate` CPI data: disc 0 (u64) ++ borsh DelegateArgs
/// { commit_frequency_ms: u32, seeds: Vec<Vec<u8>>, validator: Option<Pubkey> }.
fn ref_dlp_delegate_data(freq: u32, seeds: &[Vec<u8>], validator: Option<Address>) -> Vec<u8> {
    let mut d = 0u64.to_le_bytes().to_vec();
    d.extend_from_slice(&freq.to_le_bytes());
    d.extend_from_slice(&borsh_seeds(seeds));
    match validator {
        None => d.push(0),
        Some(v) => {
            d.push(1);
            d.extend_from_slice(v.as_ref());
        }
    }
    d
}

/// bincode(MagicBlockInstruction::ScheduleIntentBundle(MagicIntentBundleArgs)) with committed
/// account indices 2..2+k (payer = 0, magic context = 1), no actions.
fn ref_intent_data(k: usize, undelegate: bool) -> Vec<u8> {
    let mut d = 11u32.to_le_bytes().to_vec(); // variant index of ScheduleIntentBundle
    let commit_type = {
        let mut c = 0u32.to_le_bytes().to_vec(); // CommitTypeArgs::Standalone
        c.extend_from_slice(&(k as u64).to_le_bytes());
        c.extend((0..k).map(|i| 2 + i as u8));
        c
    };
    if undelegate {
        d.push(0); // commit: None
        d.push(1); // commit_and_undelegate: Some
        d.extend_from_slice(&commit_type);
        d.extend_from_slice(&0u32.to_le_bytes()); // UndelegateTypeArgs::Standalone
    } else {
        d.push(1);
        d.extend_from_slice(&commit_type);
        d.push(0);
    }
    d.push(0); // commit_finalize
    d.push(0); // commit_finalize_and_undelegate
    d.extend_from_slice(&0u64.to_le_bytes()); // standalone_actions: empty Vec
    d
}

/// The same bytes through the API crate types (guards against a mistake in the manual encoding).
fn crate_intent_data(k: usize, undelegate: bool) -> Vec<u8> {
    use magic_api::args::{CommitAndUndelegateArgs, CommitTypeArgs, MagicIntentBundleArgs, UndelegateTypeArgs};
    use magic_api::instruction::MagicBlockInstruction;
    let idx: Vec<u8> = (0..k).map(|i| 2 + i as u8).collect();
    let mut args = MagicIntentBundleArgs::default();
    if undelegate {
        args.commit_and_undelegate = Some(CommitAndUndelegateArgs {
            commit_type: CommitTypeArgs::Standalone(idx),
            undelegate_type: UndelegateTypeArgs::Standalone,
        });
    } else {
        args.commit = Some(CommitTypeArgs::Standalone(idx));
    }
    bincode::serialize(&MagicBlockInstruction::ScheduleIntentBundle(args)).unwrap()
}

fn ref_callback_data_raw(body: &[u8]) -> Vec<u8> {
    let mut d = UNDELEGATE_DISC.to_vec();
    d.extend_from_slice(body);
    d
}
fn ref_callback_data(seeds: &[Vec<u8>]) -> Vec<u8> {
    ref_callback_data_raw(&borsh_seeds(seeds))
}

// Instruction builders (own, from the header table).

fn ix_init(payer: Address, payer_signer: bool, counter: Address, sys: Address, data: Vec<u8>) -> Instruction {
    Instruction::new_with_bytes(
        COUNTER_ID,
        &data,
        vec![AccountMeta::new(payer, payer_signer), AccountMeta::new(counter, false), AccountMeta::new_readonly(sys, false)],
    )
}

fn ix_increment(c: Address) -> Instruction {
    Instruction::new_with_bytes(COUNTER_ID, &[1], vec![AccountMeta::new(c, false)])
}

/// Delegate metas in table order; `keys` overrides: [payer, counter, owner, buffer, rec, meta, sys, dlp].
fn delegate_metas(keys: [Address; 8], payer_signer: bool) -> Vec<AccountMeta> {
    vec![
        AccountMeta::new(keys[0], payer_signer),
        AccountMeta::new(keys[1], false),
        AccountMeta::new_readonly(keys[2], false),
        AccountMeta::new(keys[3], false),
        AccountMeta::new(keys[4], false),
        AccountMeta::new(keys[5], false),
        AccountMeta::new_readonly(keys[6], false),
        AccountMeta::new_readonly(keys[7], false),
    ]
}
fn delegate_keys(payer: Address, c: Address) -> [Address; 8] {
    [payer, c, COUNTER_ID, buffer_pda(&c), record_pda(&c), metadata_pda(&c), SYSTEM_ID, DLP_ID]
}
fn ix_delegate(keys: [Address; 8], payer_signer: bool, data: Vec<u8>) -> Instruction {
    Instruction::new_with_bytes(COUNTER_ID, &data, delegate_metas(keys, payer_signer))
}

fn commit_metas(payer: Address, payer_signer: bool, payer_w: bool, magic: Address, ctx: Address, cs: &[Address]) -> Vec<AccountMeta> {
    let mut m = vec![
        if payer_w { AccountMeta::new(payer, payer_signer) } else { AccountMeta::new_readonly(payer, payer_signer) },
        AccountMeta::new_readonly(magic, false),
        AccountMeta::new(ctx, false),
    ];
    m.extend(cs.iter().map(|c| AccountMeta::new(*c, false)));
    m
}
fn ix_commit(metas: Vec<AccountMeta>, undelegate: bool) -> Instruction {
    Instruction::new_with_bytes(COUNTER_ID, &[if undelegate { 4 } else { 3 }], metas)
}

fn callback_metas(c: Address, buffer: Address, buffer_signer: bool, payer: Address, sys: Address) -> Vec<AccountMeta> {
    vec![
        AccountMeta::new(c, false),
        AccountMeta::new_readonly(buffer, buffer_signer),
        AccountMeta::new(payer, true),
        AccountMeta::new_readonly(sys, false),
    ]
}

fn dlp_account(data: Vec<u8>, svm: &LiteSVM) -> Account {
    Account {
        lamports: svm.minimum_balance_for_rent_exemption(data.len()).max(1),
        data,
        owner: DLP_ID,
        executable: false,
        rent_epoch: 0,
    }
}

/// Find the single depth-2 CPI into `program` and return (data, account keys).
fn find_cpi(meta: &litesvm::types::TransactionMetadata, keys: &[Address], program: &Address) -> Vec<(Vec<u8>, Vec<Address>)> {
    let mut out = vec![];
    for list in &meta.inner_instructions {
        for ii in list {
            if ii.stack_height == 2 && keys[ii.instruction.program_id_index as usize] == *program {
                out.push((ii.instruction.data.clone(), ii.instruction.accounts.iter().map(|i| keys[*i as usize]).collect()));
            }
        }
    }
    out
}

/// Check the delegate CPI wire encoding and the delegation program's resulting records.
fn check_delegate_wire(
    base: &LiteSVM,
    meta: &litesvm::types::TransactionMetadata,
    keys: &[Address],
    payer: Address,
    c: Address,
    seeds: &[Vec<u8>],
    freq: u32,
    validator: Option<Address>,
    ctx: &str,
) {
    let cpis = find_cpi(meta, keys, &DLP_ID);
    assert_eq!(cpis.len(), 1, "{ctx}: expected exactly one delegation-program CPI, got {cpis:?}");
    let (data, accs) = &cpis[0];
    assert_eq!(data, &ref_dlp_delegate_data(freq, seeds, validator), "{ctx}: delegate CPI data");
    assert_eq!(
        accs,
        &vec![payer, c, COUNTER_ID, buffer_pda(&c), record_pda(&c), metadata_pda(&c), SYSTEM_ID],
        "{ctx}: delegate CPI account order"
    );
    // Delegation record (zero-copy after 8-byte disc): authority, owner, slot, lamports, freq.
    let rec = base.get_account(&record_pda(&c)).expect("record").data;
    assert_eq!(&rec[40..72], COUNTER_ID.as_ref(), "{ctx}: record.owner");
    if let Some(v) = validator {
        assert_eq!(&rec[8..40], v.as_ref(), "{ctx}: record.authority");
    }
    assert_eq!(u64::from_le_bytes(rec[88..96].try_into().unwrap()), freq as u64, "{ctx}: record.commit_frequency_ms");
    // Delegation metadata (borsh after 8-byte disc): last_commit_id u64, requester u8, seeds, rent_payer.
    let md = base.get_account(&metadata_pda(&c)).expect("metadata").data;
    let bs = borsh_seeds(seeds);
    assert_eq!(&md[17..17 + bs.len()], bs.as_slice(), "{ctx}: metadata.seeds");
    assert_eq!(&md[17 + bs.len()..17 + bs.len() + 32], payer.as_ref(), "{ctx}: metadata.rent_payer");
}

// ---------------------------------------------------------------------------------------------
// 1. Seeded stateful property test
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq)]
enum St {
    Absent,
    Base,
    Delegated,
}

struct Ctr {
    seeds: Vec<Vec<u8>>,
    key: Address,
    bump: u8,
    st: St,
    /// Base-layer count (committed count while delegated).
    count: u64,
    er_count: u64,
    prefund: u64,
    buf_prefund: u64,
    deleg_payer: usize,
    nonce: u64,
    /// Delegated to our validator (None makes the delegation program pick its default
    /// validator, which the harness cannot sign for, so such delegations are never settled).
    settleable: bool,
}

struct World {
    base: LiteSVM,
    er: LiteSVM,
    fee_b: Keypair,
    fee_e: Keypair,
    payers: Vec<Keypair>,
    validator: Validator,
    ctrs: Vec<Ctr>,
    rng: Rng,
    tag: String,
    stats: [usize; 8],
}

impl World {
    fn new(seed: u64) -> Self {
        let mut rng = Rng::new(seed);
        let mut base = base_layer();
        let mut er = er_layer();
        add_fakes(&mut base);
        add_fakes(&mut er);
        let fee_b = new_funded(&mut base, &mut rng);
        let fee_e = new_funded(&mut er, &mut rng);
        let payers: Vec<Keypair> = (0..3)
            .map(|_| {
                let k = new_funded(&mut base, &mut rng);
                er.airdrop(&k.pubkey(), 10 * LAMPORTS_PER_SOL).unwrap();
                k
            })
            .collect();
        let validator = Validator::new(&mut base);
        let mut ctrs: Vec<Ctr> = vec![];
        while ctrs.len() < 8 {
            // Arity 1..=4 (force every arity to appear), seed lengths 0..=32 biased to edges.
            let n = if ctrs.len() < 4 { ctrs.len() + 1 } else { 1 + rng.below(4) };
            let seeds: Vec<Vec<u8>> = (0..n)
                .map(|_| {
                    let len = match rng.below(5) {
                        0 => 32,
                        1 => 1,
                        _ => 1 + rng.below(32),
                    };
                    (0..len).map(|_| rng.next() as u8).collect()
                })
                .collect();
            let (key, bump) = counter_addr(&seeds);
            if ctrs.iter().any(|c| c.key == key) {
                continue;
            }
            ctrs.push(Ctr { seeds, key, bump, st: St::Absent, count: 0, er_count: 0, prefund: 0, buf_prefund: 0, deleg_payer: 0, nonce: 0, settleable: false });
        }
        World { base, er, fee_b, fee_e, payers, validator, ctrs, rng, tag: String::new(), stats: [0; 8] }
    }

    fn tracked(&self) -> Vec<Address> {
        let mut v: Vec<Address> = self.payers.iter().map(|p| p.pubkey()).collect();
        for c in &self.ctrs {
            v.extend([c.key, buffer_pda(&c.key), record_pda(&c.key), metadata_pda(&c.key), ubuf_pda(&c.key)]);
        }
        v.push(MAGIC_CONTEXT_ID);
        v
    }

    fn snapshot(&self) -> (Vec<Option<Account>>, Vec<Option<Account>>) {
        let t = self.tracked();
        (snap(&self.base, &t), snap(&self.er, &t))
    }

    fn expect_reject(&self, what: &str, res: &TxResult, before: &(Vec<Option<Account>>, Vec<Option<Account>>)) {
        assert!(res.is_err(), "{} {what}: hostile/invalid tx was ACCEPTED: {}", self.tag, describe(res));
        let after = self.snapshot();
        let t = self.tracked();
        for (i, k) in t.iter().enumerate() {
            assert_eq!(before.0[i], after.0[i], "{} {what}: rejected tx mutated base account {k}", self.tag);
            assert_eq!(before.1[i], after.1[i], "{} {what}: rejected tx mutated ER account {k}", self.tag);
        }
    }

    fn check_model(&self) {
        let rent = self.base.minimum_balance_for_rent_exemption(COUNTER_SIZE);
        for (i, c) in self.ctrs.iter().enumerate() {
            let tag = format!("{} ctr#{i}({} seeds, {:?})", self.tag, c.seeds.len(), c.st);
            let a = self.base.get_account(&c.key);
            match c.st {
                St::Absent => {
                    assert!(a.as_ref().is_none_or(|a| a.data.is_empty() && a.owner == SYSTEM_ID), "{tag}: absent counter has state {a:?}");
                    assert_eq!(a.as_ref().map_or(0, |a| a.lamports), c.prefund, "{tag}: absent counter lamports");
                }
                St::Base => {
                    let a = a.unwrap_or_else(|| panic!("{tag}: counter missing"));
                    assert_eq!(a.owner, COUNTER_ID, "{tag}: owner");
                    assert_eq!(a.data, ref_counter_bytes(c.count, c.bump, &c.seeds), "{tag}: base bytes");
                    assert!(a.lamports >= rent, "{tag}: not rent exempt ({})", a.lamports);
                }
                St::Delegated => {
                    let a = a.unwrap_or_else(|| panic!("{tag}: delegated counter missing"));
                    assert_eq!(a.owner, DLP_ID, "{tag}: delegated PDA owner must be the delegation program");
                    assert_eq!(a.data, ref_counter_bytes(c.count, c.bump, &c.seeds), "{tag}: delegated base bytes");
                    let e = self.er.get_account(&c.key).unwrap_or_else(|| panic!("{tag}: ER clone missing"));
                    assert_eq!(e.owner, COUNTER_ID, "{tag}: ER owner");
                    assert_eq!(e.data, ref_counter_bytes(c.er_count, c.bump, &c.seeds), "{tag}: ER bytes");
                }
            }
            let b = self.base.get_account(&buffer_pda(&c.key));
            assert!(
                b.as_ref().is_none_or(|b| b.data.is_empty() && b.lamports == c.buf_prefund),
                "{tag}: buffer PDA must be closed (or hold only griefing lamports {}), got {b:?}",
                c.buf_prefund
            );
        }
    }

    fn pick(&mut self, st: Option<St>) -> usize {
        let cand: Vec<usize> = (0..self.ctrs.len()).filter(|i| st.is_none_or(|s| self.ctrs[*i].st == s)).collect();
        if cand.is_empty() {
            self.rng.below(self.ctrs.len())
        } else {
            cand[self.rng.below(cand.len())]
        }
    }

    fn send_base(&mut self, ixs: &[Instruction], payer: Option<usize>) -> (TxResult, Vec<Address>) {
        let signers: Vec<&Keypair> = payer.map(|p| &self.payers[p]).into_iter().collect();
        xsend(&mut self.base, &self.fee_b, ixs, &signers)
    }
    fn send_er(&mut self, ixs: &[Instruction], payer: Option<usize>) -> (TxResult, Vec<Address>) {
        let signers: Vec<&Keypair> = payer.map(|p| &self.payers[p]).into_iter().collect();
        xsend(&mut self.er, &self.fee_e, ixs, &signers)
    }

    // ---- valid-shaped operations (outcome depends on model state) ----

    fn op_init(&mut self) {
        let ci = self.pick(None);
        let pi = self.rng.below(self.payers.len());
        if self.ctrs[ci].st == St::Absent && self.rng.chance(30) {
            let x = 890_880 + self.rng.below(3_000_000) as u64;
            self.base.airdrop(&self.ctrs[ci].key, x).unwrap();
            self.ctrs[ci].prefund += x;
        }
        let c = &self.ctrs[ci];
        let (key, seeds) = (c.key, c.seeds.clone());
        let payer = self.payers[pi].pubkey();
        let before = self.snapshot();
        let sum0 = lamports(&self.base, &payer) + lamports(&self.base, &key);
        let (res, _) = self.send_base(&[ix_init(payer, true, key, SYSTEM_ID, ref_init_data(&seeds))], Some(pi));
        if self.ctrs[ci].st == St::Absent {
            assert!(res.is_ok(), "{} init of absent counter failed: {}", self.tag, describe(&res));
            let sum1 = lamports(&self.base, &payer) + lamports(&self.base, &key);
            assert_eq!(sum0, sum1, "{} init: lamports not conserved between payer and counter", self.tag);
            let c = &mut self.ctrs[ci];
            c.st = St::Base;
            c.count = 0;
            c.prefund = 0;
            self.stats[0] += 1;
        } else {
            self.expect_reject("init on existing counter", &res, &before);
        }
    }

    fn op_inc_base(&mut self) {
        let ci = self.pick(None);
        let key = self.ctrs[ci].key;
        let before = self.snapshot();
        let (res, _) = self.send_base(&[ix_increment(key)], None);
        if self.ctrs[ci].st == St::Base {
            assert!(res.is_ok(), "{} base increment failed: {}", self.tag, describe(&res));
            self.ctrs[ci].count += 1;
            self.stats[1] += 1;
        } else {
            self.expect_reject("base increment of non-base counter", &res, &before);
        }
    }

    fn op_delegate(&mut self) {
        let ci = self.pick(Some(St::Base));
        let pi = self.rng.below(self.payers.len());
        let freq = match self.rng.below(4) {
            0 => u32::MAX,
            1 => 0,
            _ => self.rng.next() as u32,
        };
        let validator = if self.rng.chance(75) { Some(self.validator.pubkey()) } else { None };
        let key = self.ctrs[ci].key;
        if self.ctrs[ci].st == St::Base && self.rng.chance(20) {
            let x = 890_880 + self.rng.below(5_000_000) as u64;
            self.base.airdrop(&buffer_pda(&key), x).unwrap();
            self.ctrs[ci].buf_prefund += x;
        }
        let payer = self.payers[pi].pubkey();
        let before = self.snapshot();
        let conserved = [payer, key, buffer_pda(&key), record_pda(&key), metadata_pda(&key)];
        let sum0: u64 = conserved.iter().map(|k| lamports(&self.base, k)).sum();
        let ix = ix_delegate(delegate_keys(payer, key), true, ref_delegate_ix_data(freq, validator));
        let (res, keys) = self.send_base(&[ix], Some(pi));
        if self.ctrs[ci].st != St::Base {
            self.expect_reject("delegate of non-base counter", &res, &before);
            return;
        }
        let meta = match &res {
            Ok(m) => m.clone(),
            Err(_) => panic!(
                "{} delegate of base counter failed (buffer prefund {}): {}",
                self.tag,
                self.ctrs[ci].buf_prefund,
                describe(&res)
            ),
        };
        let sum1: u64 = conserved.iter().map(|k| lamports(&self.base, k)).sum();
        assert_eq!(sum0, sum1, "{} delegate: lamports not conserved (buffer lamports must go back to payer)", self.tag);
        assert!(is_closed(&self.base.get_account(&buffer_pda(&key))), "{} delegate: buffer PDA not closed", self.tag);
        let seeds = self.ctrs[ci].seeds.clone();
        check_delegate_wire(&self.base, &meta, &keys, payer, key, &seeds, freq, validator, &self.tag);
        clone_account(&self.base, &mut self.er, &key, &COUNTER_ID);
        let c = &mut self.ctrs[ci];
        c.buf_prefund = 0;
        c.st = St::Delegated;
        c.er_count = c.count;
        c.deleg_payer = pi;
        c.nonce = 0;
        c.settleable = validator.is_some();
        self.stats[2] += 1;
    }

    fn op_er_inc(&mut self) {
        let ci = self.pick(Some(St::Delegated));
        if self.ctrs[ci].st != St::Delegated {
            return;
        }
        let key = self.ctrs[ci].key;
        let (res, _) = self.send_er(&[ix_increment(key)], None);
        assert!(res.is_ok(), "{} ER increment failed: {}", self.tag, describe(&res));
        self.ctrs[ci].er_count += 1;
        self.stats[3] += 1;
    }

    fn op_er_commit(&mut self) {
        let mut del: Vec<usize> = (0..self.ctrs.len()).filter(|i| self.ctrs[*i].st == St::Delegated).collect();
        if del.is_empty() {
            return;
        }
        // random distinct subset of size 1..=3, random order
        for i in (1..del.len()).rev() {
            let j = self.rng.below(i + 1);
            del.swap(i, j);
        }
        let k = 1 + self.rng.below(del.len().min(3));
        let sel: Vec<usize> = del[..k].to_vec();
        let undelegate = self.rng.chance(50);
        let pi = self.rng.below(self.payers.len());
        let pw = self.rng.chance(50);
        let payer = self.payers[pi].pubkey();
        let cs: Vec<Address> = sel.iter().map(|i| self.ctrs[*i].key).collect();
        let _ = take_intents();
        let (res, _) = self.send_er(&[ix_commit(commit_metas(payer, true, pw, MAGIC_ID, MAGIC_CONTEXT_ID, &cs), undelegate)], Some(pi));
        assert!(res.is_ok(), "{} ER commit(k={k}, undelegate={undelegate}) failed: {}", self.tag, describe(&res));
        let intents = take_intents();
        assert_eq!(intents.len(), 1, "{} expected exactly one ScheduleIntentBundle CPI", self.tag);
        assert_eq!(intents[0].data, ref_intent_data(k, undelegate), "{} intent bytes (k={k}, undelegate={undelegate})", self.tag);
        let mut exp = vec![(payer, true, pw), (MAGIC_CONTEXT_ID, false, true)];
        exp.extend(cs.iter().map(|c| (*c, false, true)));
        assert_eq!(intents[0].accounts, exp, "{} intent metas", self.tag);
        self.stats[4] += 1;

        // Settle on the base layer through the real delegation program.
        for ci in sel {
            let c = &self.ctrs[ci];
            if !c.settleable {
                continue;
            }
            let undo = undelegate && c.seeds.len() <= 3;
            let er_data = self.er.get_account(&c.key).unwrap().data;
            let lam = lamports(&self.base, &c.key);
            let nonce = c.nonce + 1;
            let rent_payer = self.payers[c.deleg_payer].pubkey();
            let key = c.key;
            let res = self.validator.settle(&mut self.base, &key, &COUNTER_ID, er_data.clone(), lam, nonce, undo, &rent_payer);
            assert!(res.is_ok(), "{} settle(undelegate={undo}) of ctr#{ci} failed: {}", self.tag, describe(&res));
            let c = &mut self.ctrs[ci];
            c.nonce = nonce;
            c.count = c.er_count;
            if undo {
                c.st = St::Base;
                self.er.set_account(key, Account::default()).unwrap();
                let a = self.base.get_account(&key).unwrap();
                assert_eq!(a.data, er_data, "{} undelegated data must equal the committed ER bytes", self.tag);
                self.stats[5] += 1;
            }
        }
    }

    // ---- hostile operations: must be rejected and mutate nothing ----

    fn op_hostile(&mut self) {
        self.stats[6] += 1;
        let kind = self.rng.below(18);
        let pi = self.rng.below(self.payers.len());
        let payer = self.payers[pi].pubkey();
        match kind {
            0..=3 => {
                // Init variants on an absent counter.
                let ci = self.pick(Some(St::Absent));
                let (key, seeds) = (self.ctrs[ci].key, self.ctrs[ci].seeds.clone());
                let other = self.ctrs[(ci + 1 + self.rng.below(self.ctrs.len() - 1)) % self.ctrs.len()].key;
                let (ix, what) = match kind {
                    0 => (ix_init(payer, false, key, SYSTEM_ID, ref_init_data(&seeds)), "init: non-signer payer"),
                    1 => (ix_init(payer, true, other, SYSTEM_ID, ref_init_data(&seeds)), "init: wrong PDA"),
                    2 => (ix_init(payer, true, key, FAKE_PROG, ref_init_data(&seeds)), "init: fake system program"),
                    _ => (ix_init(key, true, key, SYSTEM_ID, ref_init_data(&seeds)), "init: payer == counter"),
                };
                let before = self.snapshot();
                let (res, _) = self.send_base(&[ix], Some(pi));
                self.expect_reject(what, &res, &before);
            }
            4..=10 => {
                // Delegate variants on a base counter.
                let ci = self.pick(Some(St::Base));
                let key = self.ctrs[ci].key;
                let other = self.ctrs[(ci + 1 + self.rng.below(self.ctrs.len() - 1)) % self.ctrs.len()].key;
                let mut keys = delegate_keys(payer, key);
                let mut signer = true;
                let mut data = ref_delegate_ix_data(u32::MAX, None);
                let what = match kind {
                    4 => {
                        signer = false;
                        "delegate: non-signer payer"
                    }
                    5 => {
                        keys[7] = FAKE_PROG;
                        "delegate: fake delegation program"
                    }
                    6 => {
                        keys[6] = FAKE_PROG;
                        "delegate: fake system program"
                    }
                    7 => {
                        keys[3] = if self.rng.chance(50) { buffer_pda(&other) } else { Address::new_from_array(self.rng.bytes32()) };
                        "delegate: wrong buffer PDA"
                    }
                    8 => {
                        let j = 4 + self.rng.below(2);
                        keys[j] = if j == 4 { record_pda(&other) } else { metadata_pda(&other) };
                        "delegate: wrong delegation record/metadata"
                    }
                    9 => {
                        let i = self.rng.below(8);
                        let j = (i + 1 + self.rng.below(7)) % 8;
                        keys[i] = keys[j];
                        "delegate: duplicate account"
                    }
                    _ => {
                        let r = self.rng.below(3);
                        if r == 0 {
                            keys[2] = [DLP_ID, SYSTEM_ID, FAKE_PROG][self.rng.below(3)];
                            "delegate: wrong owner program"
                        } else {
                            data.truncate(self.rng.below(data.len()));
                            "delegate: truncated data"
                        }
                    }
                };
                let before = self.snapshot();
                let (res, _) = self.send_base(&[ix_delegate(keys, signer, data)], Some(pi));
                self.expect_reject(what, &res, &before);
            }
            11..=14 => {
                // ER commit variants.
                let ci = self.pick(Some(St::Delegated));
                if self.ctrs[ci].st != St::Delegated {
                    return;
                }
                let key = self.ctrs[ci].key;
                let und = self.rng.chance(50);
                let mut cs = vec![key];
                let (mut magic, mut ctx, mut signer) = (MAGIC_ID, MAGIC_CONTEXT_ID, true);
                let what = match kind {
                    11 => {
                        signer = false;
                        "commit: non-signer payer"
                    }
                    12 => {
                        magic = FAKE_PROG;
                        "commit: fake Magic program"
                    }
                    13 => {
                        ctx = Address::new_from_array(self.rng.bytes32());
                        "commit: fake Magic context"
                    }
                    _ => match self.rng.below(3) {
                        0 => {
                            cs = vec![key, key];
                            "commit: duplicate counter"
                        }
                        1 => {
                            cs = vec![key; 4];
                            "commit: 4 counters"
                        }
                        _ => {
                            cs = vec![];
                            "commit: 0 counters"
                        }
                    },
                };
                let before = self.snapshot();
                let (res, _) = self.send_er(&[ix_commit(commit_metas(payer, signer, true, magic, ctx, &cs), und)], Some(pi));
                let _ = take_intents();
                self.expect_reject(what, &res, &before);
            }
            _ => {
                // Forged undelegate callback against a (preferably absent) counter.
                let ci = self.pick(Some(St::Absent));
                let c = &self.ctrs[ci];
                let (key, seeds, bump, st) = (c.key, c.seeds.clone(), c.bump, c.st);
                let other = self.ctrs[(ci + 1 + self.rng.below(self.ctrs.len() - 1)) % self.ctrs.len()].clone_seeds();
                let ub = ubuf_pda(&key);
                let forged = ref_counter_bytes(0xDEAD_BEEF, bump, &seeds);
                let saved = self.base.get_account(&ub);
                let mut buf_acc = dlp_account(forged, &self.base);
                let mut buf_key = ub;
                let mut buf_signer = true;
                let mut data = ref_callback_data(&seeds);
                let mut sys = SYSTEM_ID;
                let v = self.rng.below(8);
                let what = match v {
                    0 => {
                        buf_signer = false;
                        "callback: buffer not signer"
                    }
                    1 => {
                        buf_acc.owner = [SYSTEM_ID, COUNTER_ID, FAKE_PROG][self.rng.below(3)];
                        "callback: buffer wrong owner"
                    }
                    2 => {
                        buf_key = [buffer_pda(&key), ubuf_pda(&self.ctrs[(ci + 1) % self.ctrs.len()].key), Address::new_from_array(self.rng.bytes32())]
                            [self.rng.below(3)];
                        "callback: non-canonical buffer"
                    }
                    3 => {
                        data.push(self.rng.next() as u8);
                        "callback: trailing bytes"
                    }
                    4 => {
                        data = ref_callback_data(&other);
                        "callback: seeds do not derive the counter"
                    }
                    5 => {
                        sys = FAKE_PROG;
                        "callback: fake system program"
                    }
                    6 => {
                        data.truncate(8 + self.rng.below(data.len() - 8));
                        "callback: truncated seeds"
                    }
                    _ => {
                        if st == St::Absent {
                            data = ref_callback_data(&[]);
                            "callback: zero seeds"
                        } else {
                            "callback: target account already exists"
                        }
                    }
                };
                self.base.set_account(buf_key, buf_acc).unwrap();
                let before = self.snapshot();
                let ix = Instruction::new_with_bytes(COUNTER_ID, &data, callback_metas(key, buf_key, buf_signer, payer, sys));
                let (res, _) = self.send_base(&[ix], Some(pi));
                self.expect_reject(what, &res, &before);
                // Remove the injected buffer.
                self.base.set_account(buf_key, Account::default()).unwrap();
                if let Some(s) = saved {
                    if buf_key == ub {
                        self.base.set_account(ub, s).unwrap();
                    }
                }
            }
        }
    }

    fn step(&mut self, i: usize, seed: u64) {
        let op = self.rng.below(100);
        self.tag = format!("[seed {seed:#x} step {i} op {op}]");
        match op {
            0..=11 => self.op_init(),
            12..=21 => self.op_inc_base(),
            22..=35 => self.op_delegate(),
            36..=51 => self.op_er_inc(),
            52..=65 => self.op_er_commit(),
            _ => self.op_hostile(),
        }
        self.check_model();
    }
}

impl Ctr {
    fn clone_seeds(&self) -> Vec<Vec<u8>> {
        self.seeds.clone()
    }
}

fn run_property(seed: u64, steps: usize) {
    let mut w = World::new(seed);
    for i in 0..steps {
        w.step(i, seed);
    }
    eprintln!(
        "seed {seed:#x}: init {} inc {} delegate {} er_inc {} commits {} undelegations {} hostile {}",
        w.stats[0], w.stats[1], w.stats[2], w.stats[3], w.stats[4], w.stats[5], w.stats[6]
    );
    assert!(w.stats[2] > 0 && w.stats[4] > 0 && w.stats[5] > 0, "seed {seed:#x}: run did not exercise the full lifecycle");
}

#[test]
fn property_seed_1() {
    run_property(0x1, 400);
}
#[test]
fn property_seed_2() {
    run_property(0xC0FFEE, 400);
}
#[test]
fn property_seed_3() {
    run_property(0x5EED_5EED_5EED, 400);
}

// ---------------------------------------------------------------------------------------------
// 2. Targeted adversarial tests
// ---------------------------------------------------------------------------------------------

struct Env {
    base: LiteSVM,
    er: LiteSVM,
    fee_b: Keypair,
    fee_e: Keypair,
    alice: Keypair,
    rng: Rng,
}

fn env(seed: u64) -> Env {
    let mut rng = Rng::new(seed);
    let mut base = base_layer();
    let mut er = er_layer();
    add_fakes(&mut base);
    add_fakes(&mut er);
    let fee_b = new_funded(&mut base, &mut rng);
    let fee_e = new_funded(&mut er, &mut rng);
    let alice = new_funded(&mut base, &mut rng);
    er.airdrop(&alice.pubkey(), LAMPORTS_PER_SOL).unwrap();
    Env { base, er, fee_b, fee_e, alice, rng }
}

fn seeds_n(n: usize, tag: u8) -> Vec<Vec<u8>> {
    (0..n).map(|i| vec![tag, i as u8, 0x5A]).collect()
}

impl Env {
    fn init(&mut self, seeds: &[Vec<u8>]) -> Address {
        let (c, bump) = counter_addr(seeds);
        let (res, _) = xsend(&mut self.base, &self.fee_b, &[ix_init(self.alice.pubkey(), true, c, SYSTEM_ID, ref_init_data(seeds))], &[&self.alice]);
        assert!(res.is_ok(), "init failed: {}", describe(&res));
        assert_eq!(self.base.get_account(&c).unwrap().data, ref_counter_bytes(0, bump, seeds), "init bytes");
        c
    }
    fn delegate(&mut self, c: Address, freq: u32, v: Option<Address>) -> (TxResult, Vec<Address>) {
        let ix = ix_delegate(delegate_keys(self.alice.pubkey(), c), true, ref_delegate_ix_data(freq, v));
        xsend(&mut self.base, &self.fee_b, &[ix], &[&self.alice])
    }
    fn init_delegate_clone(&mut self, seeds: &[Vec<u8>]) -> Address {
        let c = self.init(seeds);
        let (res, _) = self.delegate(c, u32::MAX, None);
        assert!(res.is_ok(), "delegate failed: {}", describe(&res));
        clone_account(&self.base, &mut self.er, &c, &COUNTER_ID);
        c
    }
    fn base_snap(&self, keys: &[Address]) -> Vec<Option<Account>> {
        snap(&self.base, keys)
    }
}

fn assert_rejected_unchanged(what: &str, res: &TxResult, before: &[Option<Account>], after: &[Option<Account>], keys: &[Address]) {
    assert!(res.is_err(), "{what}: ACCEPTED but must be rejected: {}", describe(res));
    for (i, k) in keys.iter().enumerate() {
        assert_eq!(before[i], after[i], "{what}: rejected tx mutated {k}");
    }
}

#[test]
fn delegate_wire_matches_delegation_program_encoding() {
    // Also confirm the manual borsh encoding equals the delegation-program API crate's.
    {
        use dlp_api::args::DelegateArgs;
        let v = Address::new_from_array([9; 32]);
        let seeds = vec![b"a".to_vec(), vec![], vec![7; 32]];
        let args = DelegateArgs {
            commit_frequency_ms: 1234,
            seeds: seeds.clone(),
            validator: Some(dlp_api::compat::Pubkey::new_from_array(v.to_bytes())),
        };
        let mut exp = 0u64.to_le_bytes().to_vec();
        exp.extend(dlp_api::compat::borsh::to_vec(&args).unwrap());
        assert_eq!(exp, ref_dlp_delegate_data(1234, &seeds, Some(v)), "self-check of reference encoding");
    }
    let mut e = env(11);
    let mut n_case = 0;
    for arity in 1..=4usize {
        for (vi, freq) in [u32::MAX, 0, 0x0102_0304].into_iter().enumerate() {
            for with_v in [false, true] {
                let v = with_v.then(|| Address::new_from_array(e.rng.bytes32()));
                let seeds: Vec<Vec<u8>> = (0..arity).map(|i| vec![n_case as u8, i as u8, vi as u8, 0x77].repeat(1 + i * 2)).collect();
                n_case += 1;
                let c = e.init(&seeds);
                let payer = e.alice.pubkey();
                let before_data = e.base.get_account(&c).unwrap().data;
                let conserved = [payer, c, buffer_pda(&c), record_pda(&c), metadata_pda(&c)];
                let sum0: u64 = conserved.iter().map(|k| lamports(&e.base, k)).sum();
                let (res, keys) = e.delegate(c, freq, v);
                let ctx = format!("arity {arity} freq {freq:#x} validator {v:?}");
                let meta = res.unwrap_or_else(|err| panic!("{ctx}: delegate failed: {:?} {:?}", err.err, err.meta.logs));
                check_delegate_wire(&e.base, &meta, &keys, payer, c, &seeds, freq, v, &ctx);
                let a = e.base.get_account(&c).unwrap();
                assert_eq!(a.owner, DLP_ID, "{ctx}: PDA owner");
                assert_eq!(a.data, before_data, "{ctx}: delegated bytes must be preserved");
                assert!(is_closed(&e.base.get_account(&buffer_pda(&c))), "{ctx}: buffer not closed");
                let sum1: u64 = conserved.iter().map(|k| lamports(&e.base, k)).sum();
                assert_eq!(sum0, sum1, "{ctx}: lamports not conserved");
                // dlp_api PDA helpers agree with our derivations.
                assert_eq!(dlp_api::pda::delegation_record_pda_from_delegated_account(&c), record_pda(&c));
                assert_eq!(dlp_api::pda::delegation_metadata_pda_from_delegated_account(&c), metadata_pda(&c));
            }
        }
    }
}

#[test]
fn intent_bundle_wire_matches_magic_program_encoding() {
    for k in 1..=3 {
        for u in [false, true] {
            assert_eq!(ref_intent_data(k, u), crate_intent_data(k, u), "self-check k={k} u={u}");
        }
    }
    let mut e = env(12);
    let cs: Vec<Address> = (0..3).map(|i| e.init_delegate_clone(&seeds_n(1 + i, 40 + i as u8))).collect();
    let payer = Keypair::new_from_array(e.rng.bytes32());
    e.er.airdrop(&payer.pubkey(), LAMPORTS_PER_SOL).unwrap();
    for k in 1..=3usize {
        for undelegate in [false, true] {
            for pw in [false, true] {
                let sel: Vec<Address> = cs.iter().rev().take(k).copied().collect();
                let _ = take_intents();
                let ix = ix_commit(commit_metas(payer.pubkey(), true, pw, MAGIC_ID, MAGIC_CONTEXT_ID, &sel), undelegate);
                let (res, _) = xsend(&mut e.er, &e.fee_e, &[ix], &[&payer]);
                let ctx = format!("k={k} undelegate={undelegate} payer_writable={pw}");
                assert!(res.is_ok(), "{ctx}: {}", describe(&res));
                let got = take_intents();
                assert_eq!(got.len(), 1, "{ctx}: exactly one ScheduleIntentBundle CPI");
                assert_eq!(got[0].data, ref_intent_data(k, undelegate), "{ctx}: intent data");
                let mut exp = vec![(payer.pubkey(), true, pw), (MAGIC_CONTEXT_ID, false, true)];
                exp.extend(sel.iter().map(|c| (*c, false, true)));
                assert_eq!(got[0].accounts, exp, "{ctx}: intent metas");
            }
        }
    }
}

/// Fresh base with an absent counter and a canonical, delegation-owned undelegate buffer
/// holding `buf_data`. Returns (env, counter, bump, buffer key).
fn callback_setup(seed: u64, seeds: &[Vec<u8>], buf_data: Vec<u8>) -> (Env, Address, Address) {
    let mut e = env(seed);
    let (c, _) = counter_addr(seeds);
    let ub = ubuf_pda(&c);
    let acc = dlp_account(buf_data, &e.base);
    e.base.set_account(ub, acc).unwrap();
    (e, c, ub)
}

fn run_callback(e: &mut Env, metas: Vec<AccountMeta>, data: Vec<u8>) -> TxResult {
    let ix = Instruction::new_with_bytes(COUNTER_ID, &data, metas);
    xsend(&mut e.base, &e.fee_b, &[ix], &[&e.alice]).0
}

#[test]
fn callback_positive_control_1_to_3_seeds() {
    for n in 1..=3 {
        let seeds = seeds_n(n, 60);
        let (_, bump) = counter_addr(&seeds);
        let data = ref_counter_bytes(4242, bump, &seeds);
        let (mut e, c, ub) = callback_setup(20 + n as u64, &seeds, data.clone());
        let payer = e.alice.pubkey();
        let res = run_callback(&mut e, callback_metas(c, ub, true, payer, SYSTEM_ID), ref_callback_data(&seeds));
        assert!(res.is_ok(), "{n} seeds: valid callback rejected: {}", describe(&res));
        let a = e.base.get_account(&c).unwrap();
        assert_eq!(a.owner, COUNTER_ID, "{n} seeds: recreated owner");
        assert_eq!(a.data, data, "{n} seeds: recreated data must equal buffer data");
        assert_eq!(a.lamports, e.base.minimum_balance_for_rent_exemption(COUNTER_SIZE), "{n} seeds: rent-exempt lamports");
    }
}

#[test]
fn callback_forged_buffer_rejected() {
    let seeds = seeds_n(2, 61);
    let (_, bump) = counter_addr(&seeds);
    let data = ref_counter_bytes(31337, bump, &seeds);
    let other = counter_addr(&seeds_n(1, 99)).0;
    // (name, mutate(buffer key, buffer account, signer flag))
    type Mut = Box<dyn Fn(Address, &mut Address, &mut Account, &mut bool)>;
    let cases: Vec<(&str, Mut)> = vec![
        ("not signer", Box::new(|_, _, _, s| *s = false)),
        ("owned by system", Box::new(|_, _, a, _| a.owner = SYSTEM_ID)),
        ("owned by counter program", Box::new(|_, _, a, _| a.owner = COUNTER_ID)),
        ("owned by fake program", Box::new(|_, _, a, _| a.owner = FAKE_PROG)),
        ("undelegate-buffer of another account", Box::new(move |_, k, _, _| *k = ubuf_pda(&other))),
        ("['buffer', counter] under counter program", Box::new(|c, k, _, _| *k = buffer_pda(&c))),
        ("['undelegate-buffer', counter] under counter program", Box::new(|c, k, _, _| *k = pda(&[b"undelegate-buffer", c.as_ref()], &COUNTER_ID).0)),
        ("random key", Box::new(|_, k, _, _| *k = Address::new_from_array([0x42; 32]))),
        ("counter key itself", Box::new(|c, k, _, _| *k = c)),
    ];
    for (i, (name, m)) in cases.into_iter().enumerate() {
        let mut e = env(300 + i as u64);
        let (c, _) = counter_addr(&seeds);
        let mut key = ubuf_pda(&c);
        let mut acc = dlp_account(data.clone(), &e.base);
        let mut signer = true;
        m(c, &mut key, &mut acc, &mut signer);
        if key != c {
            e.base.set_account(key, acc).unwrap();
        }
        let keys = [c, key, ubuf_pda(&c), e.alice.pubkey()];
        let before = e.base_snap(&keys);
        let payer = e.alice.pubkey();
        let res = run_callback(&mut e, callback_metas(c, key, signer, payer, SYSTEM_ID), ref_callback_data(&seeds));
        let after = e.base_snap(&keys);
        assert_rejected_unchanged(&format!("forged buffer: {name}"), &res, &before, &after, &keys);
    }
}

#[test]
fn callback_bad_seed_payloads_rejected() {
    let seeds3 = seeds_n(3, 62);
    let mut cases: Vec<(String, Vec<Vec<u8>>, Vec<u8>)> = vec![];
    // (description, seeds that derive the target counter key, callback payload)
    let s = seeds_n(2, 63);
    let mut trailing = ref_callback_data(&s);
    trailing.push(0);
    cases.push(("trailing byte".into(), s.clone(), trailing));
    let mut trailing4 = ref_callback_data(&s);
    trailing4.extend_from_slice(&[0, 0, 0, 0]);
    cases.push(("trailing empty-seed-looking u32".into(), s.clone(), trailing4));
    cases.push(("zero seeds".into(), s.clone(), ref_callback_data(&[])));
    let s4 = seeds_n(4, 64);
    cases.push(("four seeds (v0.1 limit)".into(), s4.clone(), ref_callback_data(&s4)));
    let s5 = seeds_n(5, 65);
    cases.push(("five seeds".into(), s5.clone(), ref_callback_data(&s5)));
    let s33 = vec![vec![0xAB; 33]];
    // A 33-byte seed cannot derive a PDA; target the key of its 32-byte prefix.
    cases.push(("33-byte seed".into(), vec![vec![0xAB; 32]], ref_callback_data(&s33)));
    let mut s33b = seeds_n(1, 66);
    s33b.push(vec![1; 33]);
    cases.push(("33-byte second seed".into(), seeds_n(1, 66), ref_callback_data(&s33b)));
    cases.push(("seeds of a different PDA".into(), s.clone(), ref_callback_data(&seeds3)));
    let mut reordered = s.clone();
    reordered.reverse();
    cases.push(("reordered seeds".into(), s.clone(), ref_callback_data(&reordered)));
    let mut d = borsh_seeds(&s);
    d[0] = 3; // count says 3, only 2 present
    cases.push(("seed count larger than payload".into(), s.clone(), ref_callback_data_raw(&d)));
    let mut d = borsh_seeds(&s);
    d[4] = 200; // first seed len overruns
    cases.push(("seed length overruns payload".into(), s.clone(), ref_callback_data_raw(&d)));
    let mut d = borsh_seeds(&s);
    d[0..4].copy_from_slice(&u32::MAX.to_le_bytes());
    cases.push(("seed count u32::MAX".into(), s.clone(), ref_callback_data_raw(&d)));
    let mut d = borsh_seeds(&s);
    d[4..8].copy_from_slice(&u32::MAX.to_le_bytes());
    cases.push(("seed length u32::MAX".into(), s.clone(), ref_callback_data_raw(&d)));
    cases.push(("discriminator only".into(), s.clone(), UNDELEGATE_DISC.to_vec()));
    cases.push(("discriminator + 2 bytes".into(), s.clone(), ref_callback_data_raw(&[1, 0])));
    let mut bad_disc = ref_callback_data(&s);
    bad_disc[7] ^= 1;
    cases.push(("wrong discriminator".into(), s.clone(), bad_disc));
    let mut dropped = s.clone();
    dropped.pop();
    cases.push(("prefix of the seeds".into(), s.clone(), ref_callback_data(&dropped)));
    let mut padded = s.clone();
    padded[0].push(0);
    cases.push(("seed with an extra zero byte".into(), s.clone(), ref_callback_data(&padded)));

    for (i, (name, derive, payload)) in cases.into_iter().enumerate() {
        let (c, bump) = counter_addr(&derive);
        let (mut e, c2, ub) = callback_setup(400 + i as u64, &derive, ref_counter_bytes(7, bump, &derive));
        assert_eq!(c, c2);
        let keys = [c, ub, e.alice.pubkey()];
        let before = e.base_snap(&keys);
        let payer = e.alice.pubkey();
        let res = run_callback(&mut e, callback_metas(c, ub, true, payer, SYSTEM_ID), payload);
        let after = e.base_snap(&keys);
        assert_rejected_unchanged(&format!("callback payload: {name}"), &res, &before, &after, &keys);
    }
}

#[test]
fn callback_other_rejections() {
    let seeds = seeds_n(1, 67);
    let (c, bump) = counter_addr(&seeds);
    let data = ref_counter_bytes(5, bump, &seeds);
    // fake system program
    {
        let (mut e, c, ub) = callback_setup(500, &seeds, data.clone());
        let keys = [c, ub, e.alice.pubkey()];
        let before = e.base_snap(&keys);
        let payer = e.alice.pubkey();
        let res = run_callback(&mut e, callback_metas(c, ub, true, payer, FAKE_PROG), ref_callback_data(&seeds));
        let after = e.base_snap(&keys);
        assert_rejected_unchanged("callback: fake system program", &res, &before, &after, &keys);
    }
    // payer not signer
    {
        let (mut e, c, ub) = callback_setup(501, &seeds, data.clone());
        let keys = [c, ub, e.alice.pubkey()];
        let before = e.base_snap(&keys);
        let mut metas = callback_metas(c, ub, true, e.alice.pubkey(), SYSTEM_ID);
        metas[2].is_signer = false;
        let res = xsend(&mut e.base, &e.fee_b, &[Instruction::new_with_bytes(COUNTER_ID, &ref_callback_data(&seeds), metas)], &[]).0;
        let after = e.base_snap(&keys);
        assert_rejected_unchanged("callback: payer not signer", &res, &before, &after, &keys);
    }
    // target already exists (base counter)
    {
        let (mut e, _, ub) = callback_setup(502, &seeds, data.clone());
        e.init(&seeds);
        let keys = [c, ub, e.alice.pubkey()];
        let before = e.base_snap(&keys);
        let payer = e.alice.pubkey();
        let res = run_callback(&mut e, callback_metas(c, ub, true, payer, SYSTEM_ID), ref_callback_data(&seeds));
        let after = e.base_snap(&keys);
        assert_rejected_unchanged("callback: target exists", &res, &before, &after, &keys);
    }
    // target is currently delegated (owned by the delegation program)
    {
        let (mut e, _, ub) = callback_setup(503, &seeds, data.clone());
        e.init(&seeds);
        let (res, _) = e.delegate(c, u32::MAX, None);
        assert!(res.is_ok());
        e.base.set_account(ub, dlp_account(data.clone(), &e.base)).unwrap();
        let keys = [c, ub, e.alice.pubkey()];
        let before = e.base_snap(&keys);
        let payer = e.alice.pubkey();
        let res = run_callback(&mut e, callback_metas(c, ub, true, payer, SYSTEM_ID), ref_callback_data(&seeds));
        let after = e.base_snap(&keys);
        assert_rejected_unchanged("callback: target delegated", &res, &before, &after, &keys);
    }
    // too few accounts
    {
        let (mut e, c, ub) = callback_setup(504, &seeds, data.clone());
        let keys = [c, ub, e.alice.pubkey()];
        let before = e.base_snap(&keys);
        let mut metas = callback_metas(c, ub, true, e.alice.pubkey(), SYSTEM_ID);
        metas.pop();
        let res = run_callback(&mut e, metas, ref_callback_data(&seeds));
        let after = e.base_snap(&keys);
        assert_rejected_unchanged("callback: 3 accounts", &res, &before, &after, &keys);
    }
}

#[test]
fn callback_oversized_buffer_fails_cleanly() {
    let seeds = seeds_n(1, 68);
    for len in [10_241usize, 20_000] {
        let (mut e, c, ub) = callback_setup(600 + len as u64, &seeds, vec![0x11; len]);
        let keys = [c, ub, e.alice.pubkey()];
        let before = e.base_snap(&keys);
        let payer = e.alice.pubkey();
        let res = run_callback(&mut e, callback_metas(c, ub, true, payer, SYSTEM_ID), ref_callback_data(&seeds));
        let after = e.base_snap(&keys);
        assert_rejected_unchanged(&format!("callback with {len}-byte buffer"), &res, &before, &after, &keys);
    }
}

/// Non-144-byte buffers: either rejected cleanly, or recreated with the buffer bytes exactly.
#[test]
fn callback_buffer_size_mismatch_is_consistent() {
    let seeds = seeds_n(1, 69);
    for len in [0usize, 8, 143, 145, 1024, 10_240] {
        let buf: Vec<u8> = (0..len).map(|i| (i * 7 + 3) as u8).collect();
        let (mut e, c, ub) = callback_setup(700 + len as u64, &seeds, buf.clone());
        let keys = [c, ub, e.alice.pubkey()];
        let before = e.base_snap(&keys);
        let payer = e.alice.pubkey();
        let res = run_callback(&mut e, callback_metas(c, ub, true, payer, SYSTEM_ID), ref_callback_data(&seeds));
        let after = e.base_snap(&keys);
        match &res {
            Ok(_) => {
                let a = e.base.get_account(&c).unwrap();
                assert_eq!(a.owner, COUNTER_ID, "len {len}: owner");
                assert_eq!(a.data, buf, "len {len}: recreated data must equal buffer data byte-for-byte");
                assert!(a.lamports >= e.base.minimum_balance_for_rent_exemption(len), "len {len}: not rent exempt");
                eprintln!("buffer len {len}: ACCEPTED (exact copy)");
            }
            Err(err) => {
                eprintln!("buffer len {len}: rejected with {:?}", err.err);
                assert_rejected_unchanged(&format!("len {len}"), &res, &before, &after, &keys);
            }
        }
    }
}

#[test]
fn duplicate_accounts_in_every_slot_rejected() {
    let mut failures = vec![];
    // Init: 3 slots.
    {
        let seeds = seeds_n(2, 70);
        let (c, _) = counter_addr(&seeds);
        for i in 0..3 {
            for j in 0..3 {
                if i == j {
                    continue;
                }
                let mut e = env(800 + (i * 3 + j) as u64);
                let mut ix = ix_init(e.alice.pubkey(), true, c, SYSTEM_ID, ref_init_data(&seeds));
                ix.accounts[i].pubkey = ix.accounts[j].pubkey;
                let keys = [c, e.alice.pubkey()];
                let before = e.base_snap(&keys);
                let res = xsend(&mut e.base, &e.fee_b, &[ix], &[&e.alice]).0;
                if res.is_ok() || before != e.base_snap(&keys) {
                    failures.push(format!("init slot {i} <- slot {j}: {}", describe(&res)));
                }
            }
        }
    }
    // Delegate: 8 slots, on a base counter.
    {
        let seeds = seeds_n(1, 71);
        let (c, _) = counter_addr(&seeds);
        for i in 0..8 {
            for j in 0..8 {
                if i == j {
                    continue;
                }
                let mut e = env(900 + (i * 8 + j) as u64);
                e.init(&seeds);
                let mut keys8 = delegate_keys(e.alice.pubkey(), c);
                keys8[i] = keys8[j];
                let ix = ix_delegate(keys8, true, ref_delegate_ix_data(u32::MAX, None));
                let keys = [c, e.alice.pubkey(), buffer_pda(&c), record_pda(&c), metadata_pda(&c)];
                let before = e.base_snap(&keys);
                let res = xsend(&mut e.base, &e.fee_b, &[ix], &[&e.alice]).0;
                if res.is_ok() || before != e.base_snap(&keys) {
                    failures.push(format!("delegate slot {i} <- slot {j}: {}", describe(&res)));
                }
            }
        }
    }
    // Commit / CommitAndUndelegate: 3 + k slots.
    for k in 1..=3usize {
        for und in [false, true] {
            let n = 3 + k;
            for i in 0..n {
                for j in 0..n {
                    if i == j {
                        continue;
                    }
                    let mut e = env(1000 + (k * 100 + i * 10 + j) as u64 + und as u64 * 1000);
                    let cs: Vec<Address> = (0..k).map(|x| e.init_delegate_clone(&seeds_n(1, 72 + x as u8))).collect();
                    let mut metas = commit_metas(e.alice.pubkey(), true, true, MAGIC_ID, MAGIC_CONTEXT_ID, &cs);
                    metas[i].pubkey = metas[j].pubkey;
                    let mut keys = cs.clone();
                    keys.extend([MAGIC_CONTEXT_ID, e.alice.pubkey()]);
                    let before = snap(&e.er, &keys);
                    let _ = take_intents();
                    let res = xsend(&mut e.er, &e.fee_e, &[ix_commit(metas, und)], &[&e.alice]).0;
                    let intents = take_intents();
                    if res.is_ok() || before != snap(&e.er, &keys) {
                        failures.push(format!("commit(k={k}, undelegate={und}) slot {i} <- slot {j}: {} intents={intents:?}", describe(&res)));
                    }
                }
            }
        }
    }
    // Callback: 4 slots, near-valid state.
    {
        let seeds = seeds_n(1, 75);
        let (_, bump) = counter_addr(&seeds);
        for i in 0..4 {
            for j in 0..4 {
                if i == j {
                    continue;
                }
                let (mut e, c, ub) = callback_setup(1500 + (i * 4 + j) as u64, &seeds, ref_counter_bytes(1, bump, &seeds));
                let mut metas = callback_metas(c, ub, true, e.alice.pubkey(), SYSTEM_ID);
                metas[i].pubkey = metas[j].pubkey;
                let keys = [c, ub, e.alice.pubkey()];
                let before = e.base_snap(&keys);
                let res = run_callback(&mut e, metas, ref_callback_data(&seeds));
                if res.is_ok() || before != e.base_snap(&keys) {
                    failures.push(format!("callback slot {i} <- slot {j}: {}", describe(&res)));
                }
            }
        }
    }
    assert!(failures.is_empty(), "{} duplicate-account cases accepted or mutated state:\n{}", failures.len(), failures.join("\n"));
}

#[test]
fn fake_program_ids_rejected() {
    let mut failures = vec![];
    // Delegate with fake delegation / system program, and wrong owner program.
    let seeds = seeds_n(2, 80);
    let (c, _) = counter_addr(&seeds);
    for (slot, fake, name) in [
        (7usize, FAKE_PROG, "fake delegation program (no-op)"),
        (7, SYSTEM_ID, "system program as delegation program"),
        (7, COUNTER_ID, "counter program as delegation program"),
        (6, FAKE_PROG, "fake system program (no-op)"),
        (6, DLP_ID, "delegation program as system program"),
        (2, FAKE_PROG, "fake owner program"),
        (2, DLP_ID, "delegation program as owner program"),
    ] {
        let mut e = env(1600 + slot as u64);
        e.init(&seeds);
        let mut k8 = delegate_keys(e.alice.pubkey(), c);
        k8[slot] = fake;
        let keys = [c, e.alice.pubkey(), buffer_pda(&c), record_pda(&c), metadata_pda(&c)];
        let before = e.base_snap(&keys);
        let res = xsend(&mut e.base, &e.fee_b, &[ix_delegate(k8, true, ref_delegate_ix_data(u32::MAX, None))], &[&e.alice]).0;
        if res.is_ok() || before != e.base_snap(&keys) {
            let owner = e.base.get_account(&c).map(|a| a.owner);
            failures.push(format!("delegate: {name}: {} (counter owner now {owner:?})", describe(&res)));
        }
    }
    // Init with fake system program.
    {
        let mut e = env(1610);
        let keys = [c, e.alice.pubkey()];
        let before = e.base_snap(&keys);
        let res = xsend(&mut e.base, &e.fee_b, &[ix_init(e.alice.pubkey(), true, c, FAKE_PROG, ref_init_data(&seeds))], &[&e.alice]).0;
        if res.is_ok() || before != e.base_snap(&keys) {
            failures.push(format!("init: fake system program: {}", describe(&res)));
        }
    }
    // Commit / CommitAndUndelegate with fake Magic program / Magic context.
    for und in [false, true] {
        for (name, magic, ctx) in [
            ("fake Magic program (no-op)", FAKE_PROG, MAGIC_CONTEXT_ID),
            ("system program as Magic program", SYSTEM_ID, MAGIC_CONTEXT_ID),
            ("fake Magic context", MAGIC_ID, Address::new_from_array([0x33; 32])),
            ("Magic program as Magic context", MAGIC_ID, MAGIC_ID),
        ] {
            let mut e = env(1620 + und as u64);
            let cnt = e.init_delegate_clone(&seeds_n(1, 81));
            // Make the fake context look like the real one (same owner/data) at a different key.
            if ctx != MAGIC_CONTEXT_ID && ctx != MAGIC_ID {
                let mut real = e.er.get_account(&MAGIC_CONTEXT_ID).expect("magic context");
                real.lamports = real.lamports.max(1);
                e.er.set_account(ctx, real).unwrap();
            }
            let keys = [cnt, MAGIC_CONTEXT_ID, ctx, e.alice.pubkey()];
            let before = snap(&e.er, &keys);
            let _ = take_intents();
            let metas = commit_metas(e.alice.pubkey(), true, true, magic, ctx, &[cnt]);
            let res = xsend(&mut e.er, &e.fee_e, &[ix_commit(metas, und)], &[&e.alice]).0;
            let intents = take_intents();
            if res.is_ok() || before != snap(&e.er, &keys) {
                failures.push(format!("commit(undelegate={und}): {name}: {} intents={intents:?}", describe(&res)));
            }
        }
    }
    assert!(failures.is_empty(), "{} fake-program cases accepted or mutated state:\n{}", failures.len(), failures.join("\n"));
}

#[test]
fn non_signer_payer_rejected_everywhere() {
    let mut failures = vec![];
    let seeds = seeds_n(1, 82);
    let (c, _) = counter_addr(&seeds);
    {
        let mut e = env(1700);
        let keys = [c, e.alice.pubkey()];
        let before = e.base_snap(&keys);
        let res = xsend(&mut e.base, &e.fee_b, &[ix_init(e.alice.pubkey(), false, c, SYSTEM_ID, ref_init_data(&seeds))], &[]).0;
        if res.is_ok() || before != e.base_snap(&keys) {
            failures.push(format!("init: {}", describe(&res)));
        }
    }
    {
        let mut e = env(1701);
        e.init(&seeds);
        let keys = [c, e.alice.pubkey(), buffer_pda(&c)];
        let before = e.base_snap(&keys);
        let ix = ix_delegate(delegate_keys(e.alice.pubkey(), c), false, ref_delegate_ix_data(u32::MAX, None));
        let res = xsend(&mut e.base, &e.fee_b, &[ix], &[]).0;
        if res.is_ok() || before != e.base_snap(&keys) {
            failures.push(format!("delegate: {}", describe(&res)));
        }
    }
    for und in [false, true] {
        let mut e = env(1702 + und as u64);
        let cnt = e.init_delegate_clone(&seeds);
        let keys = [cnt, MAGIC_CONTEXT_ID];
        let before = snap(&e.er, &keys);
        let _ = take_intents();
        let res = xsend(&mut e.er, &e.fee_e, &[ix_commit(commit_metas(e.alice.pubkey(), false, true, MAGIC_ID, MAGIC_CONTEXT_ID, &[cnt]), und)], &[]).0;
        let intents = take_intents();
        if res.is_ok() || before != snap(&e.er, &keys) {
            failures.push(format!("commit(undelegate={und}): {} intents={intents:?}", describe(&res)));
        }
    }
    assert!(failures.is_empty(), "non-signer payer accepted:\n{}", failures.join("\n"));
}

/// Griefing: lamports sent to the `["buffer", counter]` PDA before delegation must not be lost or
/// stuck, and must not corrupt state.
#[test]
fn prefunded_buffer_no_loss_no_corruption() {
    for (i, x) in [890_880u64, 2_000_000, 5 * LAMPORTS_PER_SOL].into_iter().enumerate() {
        let mut e = env(1800 + i as u64);
        let seeds = seeds_n(1 + i, 83);
        let c = e.init(&seeds);
        e.base.airdrop(&buffer_pda(&c), x).unwrap();
        let keys = [e.alice.pubkey(), c, buffer_pda(&c), record_pda(&c), metadata_pda(&c)];
        let before = e.base_snap(&keys);
        let sum0: u64 = keys.iter().map(|k| lamports(&e.base, k)).sum();
        let data0 = e.base.get_account(&c).unwrap().data;
        let (res, _) = e.delegate(c, u32::MAX, None);
        match &res {
            Ok(_) => {
                let sum1: u64 = keys.iter().map(|k| lamports(&e.base, k)).sum();
                assert_eq!(sum0, sum1, "prefund {x}: lamports lost");
                assert!(is_closed(&e.base.get_account(&buffer_pda(&c))), "prefund {x}: buffer still holds lamports/data");
                let a = e.base.get_account(&c).unwrap();
                assert_eq!(a.owner, DLP_ID);
                assert_eq!(a.data, data0, "prefund {x}: delegated bytes changed");
            }
            Err(_) => {
                let after = e.base_snap(&keys);
                assert_eq!(before, after, "prefund {x}: failed delegate mutated state");
            }
        }
    }
}

/// Liveness: anyone can send lamports to the deterministic buffer address. If that makes
/// delegation fail, the counter can never be delegated (no one can drain a system-owned PDA).
/// (Note: the Rust SDK's `CreateAccount` path has the same weakness.)
#[test]
fn prefunded_buffer_does_not_block_delegation() {
    let mut e = env(1900);
    let seeds = seeds_n(1, 84);
    let c = e.init(&seeds);
    e.base.airdrop(&buffer_pda(&c), 1_000_000).unwrap();
    let (res, _) = e.delegate(c, u32::MAX, None);
    assert!(res.is_ok(), "pre-funding the buffer PDA blocks delegation forever: {}", describe(&res));
}

/// `dataLen` ≠ actual account length. Not reachable through the public instruction table (only the
/// program creates 144-byte counters), so the account is injected. Accept a clean rejection, or a
/// delegation that preserves every byte.
#[test]
fn delegate_data_len_mismatch_injected() {
    let seeds = seeds_n(1, 85);
    let (c, bump) = counter_addr(&seeds);
    for len in [143usize, 145, 200, 0] {
        let mut e = env(2000 + len as u64);
        let mut data = ref_counter_bytes(9, bump, &seeds);
        data.resize(len, 0xEE);
        let rent = e.base.minimum_balance_for_rent_exemption(len);
        e.base.set_account(c, Account { lamports: rent, data: data.clone(), owner: COUNTER_ID, executable: false, rent_epoch: 0 }).unwrap();
        let keys = [c, e.alice.pubkey(), buffer_pda(&c), record_pda(&c), metadata_pda(&c)];
        let before = e.base_snap(&keys);
        let (res, _) = e.delegate(c, u32::MAX, None);
        match &res {
            Ok(_) => {
                let a = e.base.get_account(&c).unwrap();
                eprintln!("dataLen mismatch len {len}: delegate ACCEPTED, owner {} len {}", a.owner, a.data.len());
                assert_eq!(a.owner, DLP_ID, "len {len}");
                assert_eq!(a.data, data, "len {len}: delegate with mismatched length must not truncate/extend data");
                assert!(is_closed(&e.base.get_account(&buffer_pda(&c))), "len {len}: buffer not closed");
            }
            Err(err) => {
                eprintln!("dataLen mismatch len {len}: rejected with {:?}", err.err);
                assert_eq!(before, e.base_snap(&keys), "len {len}: failed delegate mutated state");
            }
        }
    }
}

/// Undelegation of a 4-seed counter through the real delegation program must fail without
/// corrupting the delegated account (v0.1 callback limit is 1–3 seeds).
#[test]
fn four_seed_counter_undelegation_fails_cleanly() {
    let mut e = env(2100);
    let seeds = seeds_n(4, 86);
    let c = e.init(&seeds);
    let v = Validator::new(&mut e.base);
    let (res, _) = e.delegate(c, u32::MAX, Some(v.pubkey()));
    assert!(res.is_ok(), "4-seed delegate: {}", describe(&res));
    let keys = [c, buffer_pda(&c), ubuf_pda(&c), record_pda(&c), metadata_pda(&c)];
    let before = e.base_snap(&keys);
    let a = e.base.get_account(&c).unwrap();
    let mut data = a.data.clone();
    data[0] = 3;
    let res = v.settle(&mut e.base, &c, &COUNTER_ID, data.clone(), a.lamports, 1, true, &e.alice.pubkey());
    assert!(res.is_err(), "4-seed undelegation should be rejected by the callback (v0.1 limit)");
    let after = e.base_snap(&keys);
    // settle may commit before undelegating; whatever happened, the account must still be
    // delegated and hold either the old or the committed bytes, never anything else.
    let a2 = after[0].clone().expect("counter vanished");
    assert_eq!(a2.owner, DLP_ID, "4-seed counter lost its delegation owner");
    assert!(a2.data == before[0].as_ref().unwrap().data || a2.data == data, "4-seed counter bytes corrupted");
}

#[test]
fn increment_edge_cases() {
    let mut e = env(2200);
    let seeds = seeds_n(1, 87);
    let (c, bump) = counter_addr(&seeds);
    // u64::MAX must not wrap.
    let rent = e.base.minimum_balance_for_rent_exemption(COUNTER_SIZE);
    e.base
        .set_account(c, Account { lamports: rent, data: ref_counter_bytes(u64::MAX, bump, &seeds), owner: COUNTER_ID, executable: false, rent_epoch: 0 })
        .unwrap();
    let before = e.base_snap(&[c]);
    let res = xsend(&mut e.base, &e.fee_b, &[ix_increment(c)], &[]).0;
    assert_rejected_unchanged("increment at u64::MAX", &res, &before, &e.base_snap(&[c]), &[c]);
    // Increment of a delegated counter on the base layer.
    let mut e = env(2201);
    let c = e.init(&seeds);
    let (r, _) = e.delegate(c, u32::MAX, None);
    assert!(r.is_ok());
    let before = e.base_snap(&[c]);
    let res = xsend(&mut e.base, &e.fee_b, &[ix_increment(c)], &[]).0;
    assert_rejected_unchanged("base increment of delegated counter", &res, &before, &e.base_snap(&[c]), &[c]);
    // Unknown opcode / empty data.
    for data in [vec![], vec![5u8], vec![255u8]] {
        let before = e.base_snap(&[c]);
        let ix = Instruction::new_with_bytes(COUNTER_ID, &data, vec![AccountMeta::new(c, false)]);
        let res = xsend(&mut e.base, &e.fee_b, &[ix], &[]).0;
        assert_rejected_unchanged(&format!("opcode {data:?}"), &res, &before, &e.base_snap(&[c]), &[c]);
    }
}

#[test]
fn delegate_and_init_bad_data_rejected() {
    let mut failures = vec![];
    let seeds = seeds_n(2, 88);
    let (c, _) = counter_addr(&seeds);
    // Init: n_seeds 0 / 5, seed_len 33, truncated.
    let mut cases: Vec<(String, Vec<u8>)> = vec![];
    let mut d = ref_init_data(&seeds);
    d[1] = 0;
    cases.push(("init n_seeds=0".into(), d));
    let mut d = ref_init_data(&seeds);
    d[1] = 5;
    cases.push(("init n_seeds=5".into(), d));
    let mut d = ref_init_data(&seeds);
    d[2] = 33;
    cases.push(("init seed_len=33".into(), d));
    let d = ref_init_data(&seeds)[..100].to_vec();
    cases.push(("init truncated".into(), d));
    for (name, data) in cases {
        let mut e = env(2300);
        let keys = [c, e.alice.pubkey()];
        let before = e.base_snap(&keys);
        let res = xsend(&mut e.base, &e.fee_b, &[ix_init(e.alice.pubkey(), true, c, SYSTEM_ID, data)], &[&e.alice]).0;
        if res.is_ok() || before != e.base_snap(&keys) {
            failures.push(format!("{name}: {}", describe(&res)));
        }
    }
    // Delegate: truncated validator, has_validator=1 without key.
    let vk = Address::new_from_array([5; 32]);
    for (name, data) in [
        ("delegate data [2]", vec![2u8]),
        ("delegate missing validator flag", ref_delegate_ix_data(1, None)[..5].to_vec()),
        ("delegate truncated validator", ref_delegate_ix_data(1, Some(vk))[..20].to_vec()),
    ] {
        let mut e = env(2310);
        e.init(&seeds);
        let keys = [c, e.alice.pubkey(), buffer_pda(&c), record_pda(&c), metadata_pda(&c)];
        let before = e.base_snap(&keys);
        let res = xsend(&mut e.base, &e.fee_b, &[ix_delegate(delegate_keys(e.alice.pubkey(), c), true, data)], &[&e.alice]).0;
        if res.is_ok() || before != e.base_snap(&keys) {
            failures.push(format!("{name}: {}", describe(&res)));
        }
    }
    assert!(failures.is_empty(), "bad instruction data accepted:\n{}", failures.join("\n"));
}

/// The counter address holds stray lamports when the callback recreates it. The Rust SDK's
/// `CreateAccount` would fail; either outcome is acceptable as long as nothing is lost/corrupted.
#[test]
fn callback_with_prefunded_target_is_consistent() {
    let seeds = seeds_n(2, 89);
    let (_, bump) = counter_addr(&seeds);
    let data = ref_counter_bytes(77, bump, &seeds);
    let (mut e, c, ub) = callback_setup(2400, &seeds, data.clone());
    e.base.airdrop(&c, 3_000_000).unwrap();
    let keys = [c, ub, e.alice.pubkey()];
    let before = e.base_snap(&keys);
    let sum0: u64 = keys.iter().map(|k| lamports(&e.base, k)).sum();
    let payer = e.alice.pubkey();
    let res = run_callback(&mut e, callback_metas(c, ub, true, payer, SYSTEM_ID), ref_callback_data(&seeds));
    match &res {
        Ok(_) => {
            let a = e.base.get_account(&c).unwrap();
            assert_eq!(a.owner, COUNTER_ID);
            assert_eq!(a.data, data, "recreated data must equal buffer data");
            let sum1: u64 = keys.iter().map(|k| lamports(&e.base, k)).sum();
            assert_eq!(sum0, sum1, "lamports not conserved");
            eprintln!("prefunded callback target: ACCEPTED (counter lamports {})", a.lamports);
        }
        Err(err) => {
            eprintln!("prefunded callback target: rejected with {:?}", err.err);
            assert_eq!(before, e.base_snap(&keys), "failed callback mutated state");
        }
    }
}

/// k must be 1..=3. Four distinct delegated counters: reject, or schedule all four; never
/// silently drop one. Zero counters must be rejected.
#[test]
fn commit_counter_count_limits() {
    for und in [false, true] {
        let mut e = env(2500 + und as u64);
        let cs: Vec<Address> = (0..4).map(|i| e.init_delegate_clone(&seeds_n(1, 90 + i as u8))).collect();
        let payer = e.alice.pubkey();
        let _ = take_intents();
        let keys: Vec<Address> = cs.iter().copied().chain([MAGIC_CONTEXT_ID, payer]).collect();
        let before = snap(&e.er, &keys);
        let res = xsend(&mut e.er, &e.fee_e, &[ix_commit(commit_metas(payer, true, true, MAGIC_ID, MAGIC_CONTEXT_ID, &cs), und)], &[&e.alice]).0;
        let intents = take_intents();
        match &res {
            Ok(_) => {
                assert_eq!(intents.len(), 1, "undelegate={und}: 4 counters accepted without exactly one intent");
                assert_eq!(intents[0].data, crate_intent_data(4, und), "undelegate={und}: 4 counters accepted but intent does not cover all four");
                eprintln!("commit with 4 counters (undelegate={und}): ACCEPTED with full intent");
            }
            Err(err) => {
                eprintln!("commit with 4 counters (undelegate={und}): rejected with {:?}", err.err);
                assert_eq!(before, snap(&e.er, &keys), "rejected commit mutated state");
            }
        }
        let before = snap(&e.er, &keys);
        let res = xsend(&mut e.er, &e.fee_e, &[ix_commit(commit_metas(payer, true, true, MAGIC_ID, MAGIC_CONTEXT_ID, &[]), und)], &[&e.alice]).0;
        let _ = take_intents();
        assert_rejected_unchanged(&format!("commit with 0 counters (undelegate={und})"), &res, &before, &snap(&e.er, &keys), &keys);
    }
}

/// Undersized counter-owned accounts (the callback accepts buffers < 144 bytes, matching the Rust
/// SDK, so such accounts are reachable if the ER commits shorter data). Increment must reject
/// them; Init must reject them or leave a well-formed counter.
#[test]
fn undersized_counter_accounts_are_handled() {
    let seeds = seeds_n(1, 95);
    let (c, bump) = counter_addr(&seeds);
    for len in [0usize, 8, 9, 143] {
        let mut e = env(2600 + len as u64);
        let rent = e.base.minimum_balance_for_rent_exemption(len);
        let data = ref_counter_bytes(1, bump, &seeds)[..len].to_vec();
        e.base.set_account(c, Account { lamports: rent, data, owner: COUNTER_ID, executable: false, rent_epoch: 0 }).unwrap();
        let before = e.base_snap(&[c]);
        let res = xsend(&mut e.base, &e.fee_b, &[ix_increment(c)], &[]).0;
        assert_rejected_unchanged(&format!("increment of {len}-byte counter"), &res, &before, &e.base_snap(&[c]), &[c]);
        let keys = [c, e.alice.pubkey()];
        let before = e.base_snap(&keys);
        let res = xsend(&mut e.base, &e.fee_b, &[ix_init(e.alice.pubkey(), true, c, SYSTEM_ID, ref_init_data(&seeds))], &[&e.alice]).0;
        match &res {
            Ok(_) => {
                let a = e.base.get_account(&c).unwrap();
                assert_eq!(a.data, ref_counter_bytes(0, bump, &seeds), "init over {len}-byte counter left malformed state");
            }
            Err(_) => assert_eq!(before, e.base_snap(&keys), "failed init mutated state"),
        }
    }
}
