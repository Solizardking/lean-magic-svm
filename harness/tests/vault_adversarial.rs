//! Adversarial cases for `MagicExamples.Vault` with the real SPL Token program. Every rejected
//! instruction must leave the state and the vault byte-identical (`Env::exec`), and the custody
//! invariant must hold after each one.

use magic_svm_test::token::{self, TOKEN_2022_ID, TOKEN_ID};
use magic_svm_test::vault::{self, Env, PROGRAM_ID};
use magic_svm_test::*;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::error::InstructionError as E;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction_error::TransactionError;
use spl_token_interface::instruction::AuthorityType;

/// SPL Token custom errors (`TokenError`).
const TOKEN_INSUFFICIENT_FUNDS: u32 = 1;
const TOKEN_MINT_MISMATCH: u32 = 3;
const TOKEN_OWNER_MISMATCH: u32 = 4;

fn new_mint(env: &mut Env, program: &Address) -> Address {
    let kp = Keypair::new();
    token::create_mint(&mut env.svm, &env.minter, &kp, &env.minter.pubkey(), vault::DECIMALS, program);
    kp.pubkey()
}

fn token_account(env: &mut Env, mint: &Address, owner: &Address, program: &Address) -> Address {
    let kp = Keypair::new();
    token::create_account(&mut env.svm, &env.minter, &kp, mint, owner, program);
    kp.pubkey()
}

/// Send `ix` and return its error, checking that no state was created for `mint`.
fn init_err(env: &mut Env, payer: &Keypair, mint: &Address, ix: Instruction) -> E {
    let err = ix_err(send(&mut env.svm, payer, &[ix], &[]));
    let state = vault::state_address(mint, &env.validator.pubkey()).0;
    assert!(env.svm.get_account(&state).is_none_or(|a| a.data.is_empty()), "state must not exist");
    err
}

#[test]
#[allow(deprecated)] // the program returns ProgramError::NotEnoughAccountKeys
fn init_rejects_bad_vaults_and_mints() {
    let mut env = Env::new();
    let payer = funded(&mut env.svm);
    let p = payer.pubkey();
    let mint = new_mint(&mut env, &TOKEN_ID);
    let val = env.validator.pubkey();
    let auth = vault::authority(&vault::state_address(&mint, &val).0).0;
    let good = token_account(&mut env, &mint, &auth, &TOKEN_ID);
    let attacker = Keypair::new();

    // Wrong mint: a vault of another mint, owned by this state's authority.
    let other_mint = new_mint(&mut env, &TOKEN_ID);
    let v = token_account(&mut env, &other_mint, &auth, &TOKEN_ID);
    assert_eq!(init_err(&mut env, &payer, &mint, vault::init(&p, &mint, &v, &val)), E::InvalidAccountData, "wrong mint");
    // Attacker-owned vault; a vault owned by another state's authority.
    let v = token_account(&mut env, &mint, &attacker.pubkey(), &TOKEN_ID);
    assert_eq!(init_err(&mut env, &payer, &mint, vault::init(&p, &mint, &v, &val)), E::IllegalOwner, "attacker vault");
    let other_auth = vault::authority(&env.state).0;
    let v = token_account(&mut env, &mint, &other_auth, &TOKEN_ID);
    assert_eq!(init_err(&mut env, &payer, &mint, vault::init(&p, &mint, &v, &val)), E::IllegalOwner, "other state's vault");

    // Vault with a close authority (created under a temporary owner, then handed to the PDA).
    let tmp = funded(&mut env.svm);
    let v = token_account(&mut env, &mint, &tmp.pubkey(), &TOKEN_ID);
    token::set_authority(&mut env.svm, &tmp, &v, Some(&attacker.pubkey()), AuthorityType::CloseAccount);
    token::set_authority(&mut env.svm, &tmp, &v, Some(&auth), AuthorityType::AccountOwner);
    assert_eq!(init_err(&mut env, &payer, &mint, vault::init(&p, &mint, &v, &val)), E::InvalidAccountData, "close authority");
    // Vault with a delegate. SPL Token clears the delegate on an owner change and only the PDA
    // could approve, so this is unreachable through the token program; inject it.
    let v = token_account(&mut env, &mint, &auth, &TOKEN_ID);
    let mut acc = env.svm.get_account(&v).unwrap();
    acc.data[72..76].copy_from_slice(&1u32.to_le_bytes());
    acc.data[76..108].copy_from_slice(attacker.pubkey().as_ref());
    env.svm.set_account(v, acc).unwrap();
    assert_eq!(init_err(&mut env, &payer, &mint, vault::init(&p, &mint, &v, &val)), E::InvalidAccountData, "delegate");

    // Frozen vault: a mint with a freeze authority, the account frozen by the real program.
    let fmint = Keypair::new();
    let rent = env.svm.minimum_balance_for_rent_exemption(token::MINT_LEN);
    let mut create = vec![0u8; 4];
    create.extend(rent.to_le_bytes());
    create.extend((token::MINT_LEN as u64).to_le_bytes());
    create.extend(TOKEN_ID.to_bytes());
    let create = Instruction::new_with_bytes(SYSTEM_ID, &create, vec![AccountMeta::new(p, true), AccountMeta::new(fmint.pubkey(), true)]);
    let init_mint = spl_token_interface::instruction::initialize_mint2(&TOKEN_ID, &fmint.pubkey(), &p, Some(&p), 6).unwrap();
    env.svm.expire_blockhash();
    let tx = solana_transaction::Transaction::new_signed_with_payer(&[create, init_mint], Some(&p), &[&payer, &fmint], env.svm.latest_blockhash());
    ok(env.svm.send_transaction(tx));
    let fmint = fmint.pubkey();
    let fauth = vault::authority(&vault::state_address(&fmint, &val).0).0;
    let v = token_account(&mut env, &fmint, &fauth, &TOKEN_ID);
    let freeze = spl_token_interface::instruction::freeze_account(&TOKEN_ID, &v, &fmint, &p, &[]).unwrap();
    ok(send(&mut env.svm, &payer, &[freeze], &[]));
    assert_eq!(init_err(&mut env, &payer, &fmint, vault::init(&p, &fmint, &v, &val)), E::InvalidAccountData, "frozen vault");

    // Token-2022 mint and vault; a classic mint with a Token-2022 vault; a wallet as the mint.
    let m22 = new_mint(&mut env, &TOKEN_2022_ID);
    let auth22 = vault::authority(&vault::state_address(&m22, &val).0).0;
    let v22 = token_account(&mut env, &m22, &auth22, &TOKEN_2022_ID);
    assert_eq!(init_err(&mut env, &payer, &m22, vault::init(&p, &m22, &v22, &val)), E::IllegalOwner, "Token-2022 mint");
    let v22 = token_account(&mut env, &m22, &auth, &TOKEN_2022_ID);
    assert_eq!(init_err(&mut env, &payer, &mint, vault::init(&p, &mint, &v22, &val)), E::IllegalOwner, "Token-2022 vault");
    let wallet = funded(&mut env.svm).pubkey();
    assert_eq!(init_err(&mut env, &payer, &wallet, vault::init(&p, &wallet, &good, &val)), E::IllegalOwner, "wallet as mint");

    // Non-canonical state address (another mint's state), unsigned payer, wrong system program,
    // duplicate accounts, too few accounts.
    let mut ix = vault::init(&p, &mint, &good, &val);
    ix.accounts[1].pubkey = vault::state_address(&other_mint, &val).0;
    assert_eq!(init_err(&mut env, &payer, &mint, ix), E::InvalidSeeds, "state of another mint");
    let mut ix = vault::init(&p, &mint, &good, &val);
    ix.accounts[1].pubkey = vault::state_address(&mint, &attacker.pubkey()).0;
    assert_eq!(init_err(&mut env, &payer, &mint, ix), E::InvalidSeeds, "state of another validator");
    let mut ix = vault::init(&p, &mint, &good, &val);
    ix.accounts[0].is_signer = false;
    let fee = funded(&mut env.svm);
    assert_eq!(init_err(&mut env, &fee, &mint, ix), E::MissingRequiredSignature, "unsigned payer");
    let mut ix = vault::init(&p, &mint, &good, &val);
    ix.accounts[4].pubkey = TOKEN_ID;
    assert_eq!(init_err(&mut env, &payer, &mint, ix), E::IncorrectProgramId, "fake system program");
    let mut ix = vault::init(&p, &mint, &good, &val);
    ix.accounts[3].pubkey = mint;
    assert_eq!(init_err(&mut env, &payer, &mint, ix), E::InvalidAccountData, "vault = mint (duplicate)");
    let mut ix = vault::init(&p, &mint, &good, &val);
    ix.accounts.pop();
    assert_eq!(init_err(&mut env, &payer, &mint, ix), E::NotEnoughAccountKeys, "too few accounts");

    // An all-zero validator; data without the validator.
    let ix = vault::init(&p, &mint, &good, &Address::default());
    assert_eq!(init_err(&mut env, &payer, &mint, ix), E::InvalidArgument, "zero validator");
    let mut ix = vault::init(&p, &mint, &good, &val);
    ix.data.truncate(32);
    assert_eq!(init_err(&mut env, &payer, &mint, ix), E::InvalidInstructionData, "short init data");

    // The good vault works once; a second init fails.
    ok(send(&mut env.svm, &payer, &[vault::init(&p, &mint, &good, &val)], &[]));
    let s = vault::State::decode(&env.svm.get_account(&vault::state_address(&mint, &val).0).unwrap().data);
    assert_eq!((s.mint, s.vault, s.validator, s.total()), (mint, good, val, 0));
    let ix = vault::init(&p, &mint, &good, &val);
    assert_eq!(ix_err(send(&mut env.svm, &payer, &[ix], &[])), E::AccountAlreadyInitialized, "re-init");

    // The validator is part of the state's address: initializing the vault of a mint first does
    // not stop another validator's vault for the same mint, and neither can see the other's ledger.
    let other = attacker.pubkey();
    let other_state = vault::state_address(&mint, &other).0;
    let v = token_account(&mut env, &mint, &vault::authority(&other_state).0, &TOKEN_ID);
    ok(send(&mut env.svm, &payer, &[vault::init(&p, &mint, &v, &other)], &[]));
    let s = vault::State::decode(&env.svm.get_account(&other_state).unwrap().data);
    assert_eq!((s.mint, s.vault, s.validator), (mint, v, other));
}

#[test]
#[allow(deprecated)] // the program returns ProgramError::NotEnoughAccountKeys
fn deposit_withdraw_reject_wrong_accounts() {
    let mut env = Env::new();
    let u = env.user(1_000);
    let uk = u.pubkey();
    ok(env.deposit(&u, 0, 500));
    let attacker = Keypair::new();
    let mint = env.mint;
    let rogue = token_account(&mut env, &mint, &attacker.pubkey(), &TOKEN_ID);
    let other_mint = new_mint(&mut env, &TOKEN_ID);

    for withdraw in [false, true] {
        let ix = |env: &Env| if withdraw { env.withdraw_ix(&uk, 0, 10) } else { env.deposit_ix(&uk, 0, 10) };
        let what = if withdraw { "withdraw" } else { "deposit" };
        // Token-2022 and fake token programs.
        for prog in [TOKEN_2022_ID, SYSTEM_ID, PROGRAM_ID] {
            let mut i = ix(&env);
            i.accounts[5].pubkey = prog;
            assert_eq!(ix_err(env.exec(&u, i)), E::IncorrectProgramId, "{what}: token program {prog}");
        }
        // Attacker-owned token account substituted for the vault; wrong mint.
        let mut i = ix(&env);
        i.accounts[3].pubkey = rogue;
        assert_eq!(ix_err(env.exec(&u, i)), E::InvalidAccountData, "{what}: rogue vault");
        let mut i = ix(&env);
        i.accounts[4].pubkey = other_mint;
        assert_eq!(ix_err(env.exec(&u, i)), E::InvalidAccountData, "{what}: wrong mint");
        // Slot out of range, zero amount, short data, too few accounts.
        for slot in [16, 255] {
            let mut i = ix(&env);
            i.data[1] = slot;
            assert_eq!(ix_err(env.exec(&u, i)), E::InvalidArgument, "{what}: slot {slot}");
        }
        let mut i = ix(&env);
        i.data[2..10].copy_from_slice(&0u64.to_le_bytes());
        assert_eq!(ix_err(env.exec(&u, i)), E::InvalidArgument, "{what}: zero amount");
        let mut i = ix(&env);
        i.data.truncate(9);
        assert_eq!(ix_err(env.exec(&u, i)), E::InvalidInstructionData, "{what}: short data");
        let mut i = ix(&env);
        i.accounts.pop();
        assert_eq!(ix_err(env.exec(&u, i)), E::NotEnoughAccountKeys, "{what}: too few accounts");
        // Unsigned user; read-only state; a copy of the state owned by another program.
        let mut i = ix(&env);
        i.accounts[0].is_signer = false;
        let payer = funded(&mut env.svm);
        assert_eq!(ix_err(env.exec(&payer, i)), E::MissingRequiredSignature, "{what}: unsigned user");
        let mut i = ix(&env);
        i.accounts[1].is_writable = false;
        assert_eq!(ix_err(env.exec(&u, i)), E::InvalidAccountData, "{what}: read-only state");
        let fake = Address::new_unique();
        let acc = env.svm.get_account(&env.state).unwrap();
        env.svm.set_account(fake, Account { owner: Address::new_unique(), ..acc }).unwrap();
        let mut i = ix(&env);
        i.accounts[1].pubkey = fake;
        assert_eq!(ix_err(env.exec(&u, i)), E::IllegalOwner, "{what}: foreign state");
        // The user's token account is the vault (a duplicate account entry).
        let mut i = ix(&env);
        i.accounts[2].pubkey = env.vault;
        assert_eq!(ix_err(env.exec(&u, i)), E::InvalidAccountData, "{what}: token account = vault");
        // The state as the token account (duplicate).
        let mut i = ix(&env);
        i.accounts[2].pubkey = env.state;
        assert_eq!(ix_err(env.exec(&u, i)), E::InvalidAccountData, "{what}: token account = state");
    }
    assert_eq!(env.read().slots[0], (uk, 500), "nothing moved");
}

#[test]
fn deposit_source_and_slot_rules() {
    let mut env = Env::new();
    let u = env.user(100);
    let uk = u.pubkey();
    let victim = env.user(50);
    let victim_ata = env.ata(&victim.pubkey());
    ok(env.deposit(&victim, 3, 10));

    // Someone else's token account (the user is neither owner nor delegate).
    let mut i = env.deposit_ix(&uk, 0, 10);
    i.accounts[2].pubkey = victim_ata;
    assert_eq!(ix_err(env.exec(&u, i)), E::Custom(TOKEN_OWNER_MISMATCH), "stolen source");
    // More than the wallet holds.
    assert_eq!(ix_err(env.deposit(&u, 0, 101)), E::Custom(TOKEN_INSUFFICIENT_FUNDS));
    // Into another user's slot.
    assert_eq!(ix_err(env.deposit(&u, 3, 10)), E::MissingRequiredSignature, "someone else's slot");
    // An approved delegate may deposit the owner's tokens; the credit is the delegate's.
    token::approve(&mut env.svm, &victim, &victim_ata, &uk, 20);
    let mut i = env.deposit_ix(&uk, 0, 20);
    i.accounts[2].pubkey = victim_ata;
    ok(env.exec(&u, i));
    assert_eq!(env.read().slots[0], (uk, 20));
    // A user may hold several slots.
    ok(env.deposit(&u, 1, 30));
    assert_eq!(env.read().slots[1], (uk, 30));
}

#[test]
fn withdraw_balance_owner_and_destination_rules() {
    let mut env = Env::new();
    let a = env.user(1_000);
    let b = env.user(1_000);
    ok(env.deposit(&a, 0, 300));
    ok(env.deposit(&b, 1, 200));

    // More than the balance; another user's balance; a free slot.
    assert_eq!(ix_err(env.withdraw(&a, 0, 301)), E::InsufficientFunds);
    assert_eq!(ix_err(env.withdraw(&a, 0, u64::MAX)), E::InsufficientFunds);
    assert_eq!(ix_err(env.withdraw(&a, 1, 1)), E::MissingRequiredSignature, "b's slot");
    assert_eq!(ix_err(env.withdraw(&a, 2, 1)), E::MissingRequiredSignature, "free slot");
    // Wrong vault authority account: the CPI signer seeds do not match it.
    let mut i = env.withdraw_ix(&a.pubkey(), 0, 10);
    i.accounts[6].pubkey = vault::authority(&Address::new_unique()).0;
    assert!(env.exec(&a, i).is_err(), "wrong vault authority");
    // Destination = vault or state (duplicate entries), a token account of another mint.
    let mut i = env.withdraw_ix(&a.pubkey(), 0, 10);
    i.accounts[2].pubkey = env.vault;
    assert_eq!(ix_err(env.exec(&a, i)), E::InvalidAccountData, "dst = vault");
    let mut i = env.withdraw_ix(&a.pubkey(), 0, 10);
    i.accounts[2].pubkey = env.state;
    assert_eq!(ix_err(env.exec(&a, i)), E::InvalidAccountData, "dst = state");
    let other_mint = new_mint(&mut env, &TOKEN_ID);
    let wrong = token_account(&mut env, &other_mint, &a.pubkey(), &TOKEN_ID);
    let mut i = env.withdraw_ix(&a.pubkey(), 0, 10);
    i.accounts[2].pubkey = wrong;
    assert_eq!(ix_err(env.exec(&a, i)), E::Custom(TOKEN_MINT_MISMATCH), "dst of another mint");
    // Any token account of the mint is a valid destination (the slot owner signs and chooses).
    let b_ata = env.ata(&b.pubkey());
    let mut i = env.withdraw_ix(&a.pubkey(), 0, 10);
    i.accounts[2].pubkey = b_ata;
    ok(env.exec(&a, i));
    assert_eq!(token::amount(&env.svm, &b_ata), 810);
    assert_eq!(env.read().slots[0], (a.pubkey(), 290));
    assert_eq!(env.read().slots[1], (b.pubkey(), 200), "b's balance untouched");
}

#[test]
fn transfer_rules() {
    let mut env = Env::new();
    let a = env.user(1_000);
    let b = env.user(1_000);
    ok(env.deposit(&a, 0, 300));
    ok(env.deposit(&b, 1, 200));
    assert_eq!(ix_err(env.transfer(&a, 0, 0, 1)), E::InvalidArgument, "same slot");
    assert_eq!(ix_err(env.transfer(&a, 0, 2, 1)), E::InvalidArgument, "to a free slot");
    assert_eq!(ix_err(env.transfer(&a, 0, 16, 1)), E::InvalidArgument, "to out of range");
    assert_eq!(ix_err(env.transfer(&a, 0, 1, 0)), E::InvalidArgument, "zero amount");
    assert_eq!(ix_err(env.transfer(&a, 1, 0, 1)), E::MissingRequiredSignature, "from b's slot");
    assert_eq!(ix_err(env.transfer(&a, 0, 1, 301)), E::InsufficientFunds);
    let mut i = vault::transfer(&a.pubkey(), &env.state, 0, 1, 1);
    i.accounts[0].is_signer = false;
    let payer = funded(&mut env.svm);
    assert_eq!(ix_err(env.exec(&payer, i)), E::MissingRequiredSignature, "unsigned");
    ok(env.transfer(&a, 0, 1, 300));
    assert_eq!(env.read().slots[..2], [(a.pubkey(), 0), (b.pubkey(), 500)]);
    // b withdraws what a moved to it.
    ok(env.withdraw(&b, 1, 500));
    assert_eq!(env.vault_amount(), 0);
}

#[test]
fn deposit_withdraw_rejected_while_delegated() {
    let mut env = Env::new();
    let u = env.user(1_000);
    ok(env.deposit(&u, 0, 500));
    let state = env.state;
    let payer = funded(&mut env.svm);
    ok(env.exec(&payer, vault::delegate(&payer.pubkey(), &state, u32::MAX)));
    assert_eq!(ix_err(env.deposit(&u, 0, 10)), E::IllegalOwner, "base deposit");
    assert_eq!(ix_err(env.withdraw(&u, 0, 10)), E::IllegalOwner, "base withdraw");

    // ER simulation: rejected by the ER's writable-account rule before execution.
    let mut er = env.to_er();
    er.airdrop(&u.pubkey(), LAMPORTS_PER_SOL).unwrap();
    for ix in [env.deposit_ix(&u.pubkey(), 0, 10), env.withdraw_ix(&u.pubkey(), 0, 10)] {
        assert_eq!(send_er(&mut er, &u, &[ix], &[state]).unwrap_err().err, TransactionError::InvalidWritableAccount);
    }
    // Signing does not exempt a token account: keypair-backed token accounts marked as signers
    // are still non-delegated writable accounts.
    for mut ix in [env.deposit_ix(&u.pubkey(), 0, 10), env.withdraw_ix(&u.pubkey(), 0, 10)] {
        ix.accounts[2].is_signer = true;
        ix.accounts[3].is_signer = true;
        assert_eq!(send_er(&mut er, &u, &[ix], &[state]).unwrap_err().err, TransactionError::InvalidWritableAccount);
    }
    // Delegating twice fails (the delegation program owns the state now).
    let ix = vault::delegate(&payer.pubkey(), &state, u32::MAX);
    assert_eq!(ix_err(send(&mut env.svm, &payer, &[ix], &[])), E::IllegalOwner, "double delegate");
    // The base vault never moved.
    assert_eq!(env.vault_amount(), 500);
}

#[test]
fn donation_is_owed_to_nobody() {
    let mut env = Env::new();
    let a = env.user(300);
    let b = env.user(200);
    ok(env.deposit(&a, 0, 300));
    env.donate(77);
    ok(env.deposit(&b, 1, 200));
    assert_eq!(env.vault_amount(), 577);
    ok(env.withdraw(&a, 0, 300));
    ok(env.withdraw(&b, 1, 200));
    assert_eq!(env.vault_amount(), 77, "only the donation stays");
    assert_eq!(ix_err(env.withdraw(&a, 0, 1)), E::InsufficientFunds, "no one can withdraw it");
}

#[test]
fn delegate_rejects_bad_accounts() {
    let mut env = Env::new();
    let payer = funded(&mut env.svm);
    let p = payer.pubkey();
    let state = env.state;
    let mut i = vault::delegate(&p, &state, u32::MAX);
    i.accounts[1].is_writable = false;
    assert_eq!(ix_err(env.exec(&payer, i)), E::InvalidAccountData, "read-only state");
    let mut i = vault::delegate(&p, &state, u32::MAX);
    i.accounts[0].is_signer = false;
    let fee = funded(&mut env.svm);
    assert_eq!(ix_err(env.exec(&fee, i)), E::MissingRequiredSignature, "unsigned payer");
    let mut i = vault::delegate(&p, &state, u32::MAX);
    i.accounts[3].pubkey = Address::new_unique();
    assert!(env.exec(&payer, i).is_err(), "wrong buffer");
    let mut i = vault::delegate(&p, &state, u32::MAX);
    i.data.truncate(4);
    assert_eq!(ix_err(env.exec(&payer, i)), E::InvalidInstructionData, "short data");
    assert_eq!(env.svm.get_account(&state).unwrap().owner, PROGRAM_ID, "still the program's");
}

/// The delegation record's validator (`authority`, bytes 8..40).
fn recorded_validator(env: &Env) -> Address {
    let rec = env.svm.get_account(&dlp_api::pda::delegation_record_pda_from_delegated_account(&env.state)).unwrap();
    Address::try_from(&rec.data[8..40]).unwrap()
}

#[test]
fn delegation_is_pinned_to_the_stored_validator() {
    let mut env = Env::new();
    let u = env.user(1_000);
    ok(env.deposit(&u, 0, 600));
    let state = env.state;
    let stored = env.validator.pubkey();
    assert_eq!(env.read().validator, stored);

    // A payer asks for its own validator (old-format trailing `has_validator, validator` bytes):
    // ignored, the state is delegated to the stored validator.
    let rogue = Validator::new(&mut env.svm);
    let payer = funded(&mut env.svm);
    let mut ix = vault::delegate(&payer.pubkey(), &state, u32::MAX);
    ix.data.push(1);
    ix.data.extend(rogue.pubkey().to_bytes());
    ok(env.exec(&payer, ix));
    assert_eq!(recorded_validator(&env), stored, "delegated to the stored validator, not the payer's");

    // The other validator cannot commit or undelegate; the stored one settles normally.
    let mut er = env.to_er();
    er.airdrop(&u.pubkey(), LAMPORTS_PER_SOL).unwrap();
    let p = funded(&mut er);
    ok(send(&mut er, &p, &[vault::commit(&p.pubkey(), &state, true)], &[]));
    let snap = er.get_account(&state).unwrap();
    let res = rogue.settle(&mut env.svm, &state, &PROGRAM_ID, snap.data.clone(), snap.lamports, 1, true, &payer.pubkey());
    // dlp `CommitState` rejects it: `InvalidAuthority` (custom 0) on the first instruction.
    assert_eq!(res.unwrap_err().err, TransactionError::InstructionError(0, E::Custom(0)), "a different validator cannot settle");
    assert_eq!(env.svm.get_account(&state).unwrap().owner, DLP_ID, "still delegated");
    ok(env.validator.settle(&mut env.svm, &state, &PROGRAM_ID, snap.data.clone(), snap.lamports, 1, true, &payer.pubkey()));
    assert_eq!(env.svm.get_account(&state).unwrap().owner, PROGRAM_ID, "undelegated by the stored validator");
    assert_eq!(env.read().validator, stored, "validator survives the round trip");
    ok(env.withdraw(&u, 0, 600));
    assert_eq!(env.vault_amount(), 0);

    // Re-delegating (no trailing bytes) again records the stored validator.
    let payer2 = funded(&mut env.svm);
    ok(env.exec(&payer2, vault::delegate(&payer2.pubkey(), &state, 1_000)));
    assert_eq!(recorded_validator(&env), stored);
}
