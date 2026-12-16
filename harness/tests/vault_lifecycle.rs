//! Vault custody lifecycle against the real SPL Token program and the real delegation program:
//! init over a pre-created vault → deposits → base withdraw / transfer → delegate (any signer) →
//! ER transfers (deposit / withdraw rejected on both layers) → commit → commit + undelegate →
//! validator settles → undelegate callback → withdraw everything. `Env` checks
//! `vault.amount == Σ ledger` after every instruction.

use magic_svm_test::token::{self, TOKEN_ID};
use magic_svm_test::vault::{self, Env, DECIMALS, PROGRAM_ID, STATE_SIZE};
use magic_svm_test::*;
use solana_instruction::error::InstructionError as E;
use solana_signer::Signer;
use solana_transaction_error::TransactionError;

#[test]
fn full_custody_lifecycle_through_delegation() {
    let mut env = Env::new();
    let state = env.state;
    let (auth, auth_bump) = vault::authority(&state);
    let acc = env.svm.get_account(&env.vault).unwrap();
    assert_eq!(acc.owner, TOKEN_ID);
    assert_eq!(&acc.data[32..64], auth.as_ref(), "vault token owner = vault authority PDA");
    let s = env.read();
    assert_eq!(env.svm.get_account(&state).unwrap().data.len(), STATE_SIZE);
    assert_eq!((s.bump, s.auth_bump, s.decimals), (vault::state_address(&env.mint).1, auth_bump, DECIMALS));
    assert_eq!((s.mint, s.vault, s.total()), (env.mint, env.vault, 0));

    // Base layer: three users deposit, one withdraws, one moves ledger balance to another.
    let alice = env.user(1_000);
    let bob = env.user(500);
    let carol = env.user(200);
    ok(env.deposit(&alice, 0, 1_000));
    ok(env.deposit(&bob, 1, 500));
    ok(env.deposit(&carol, 2, 200));
    assert_eq!(env.vault_amount(), 1_700);
    assert_eq!(token::amount(&env.svm, &env.ata(&alice.pubkey())), 0, "alice's tokens moved into the vault");
    ok(env.withdraw(&alice, 0, 100));
    ok(env.transfer(&alice, 0, 1, 50));
    let s = env.read();
    assert_eq!(s.slots[0], (alice.pubkey(), 850));
    assert_eq!(s.slots[1], (bob.pubkey(), 550));
    assert_eq!(s.slots[2], (carol.pubkey(), 200));

    // Any signer delegates; base deposit / withdraw / transfer stop.
    let validator = Validator::new(&mut env.svm);
    let stranger = funded(&mut env.svm);
    ok(env.exec(&stranger, vault::delegate(&stranger.pubkey(), &state, u32::MAX, Some(validator.pubkey()))));
    assert_eq!(env.svm.get_account(&state).unwrap().owner, DLP_ID);
    assert_eq!(ix_err(env.deposit(&carol, 2, 1)), E::IllegalOwner, "base deposit while delegated");
    assert_eq!(ix_err(env.withdraw(&carol, 2, 1)), E::IllegalOwner, "base withdraw while delegated");
    assert_eq!(ix_err(env.transfer(&carol, 2, 0, 1)), E::IllegalOwner, "base transfer while delegated");

    // ER: ledger transfers work; deposit / withdraw are rejected (the vault is not delegated).
    let mut er = env.to_er();
    for kp in [&alice, &bob, &carol] {
        er.airdrop(&kp.pubkey(), LAMPORTS_PER_SOL).unwrap();
    }
    ok(send_er(&mut er, &bob, &[vault::transfer(&bob.pubkey(), &state, 1, 2, 300)], &[state]));
    ok(send_er(&mut er, &carol, &[vault::transfer(&carol.pubkey(), &state, 2, 0, 20)], &[state]));
    for ix in [env.deposit_ix(&carol.pubkey(), 2, 1), env.withdraw_ix(&carol.pubkey(), 2, 1)] {
        assert_eq!(send_er(&mut er, &carol, &[ix], &[state]).unwrap_err().err, TransactionError::InvalidWritableAccount);
    }
    let er_state = vault::State::decode(&er.get_account(&state).unwrap().data);
    assert_eq!(er_state.slots[..3].iter().map(|s| s.1).collect::<Vec<_>>(), [870, 250, 480]);
    assert_eq!(er_state.total(), 1_600, "ER transfers conserve the ledger");

    // Any payer commits, then commits and undelegates.
    let p = funded(&mut er);
    take_intents();
    ok(send(&mut er, &p, &[vault::commit(&p.pubkey(), &state, false)], &[]));
    ok(send(&mut er, &p, &[vault::commit(&p.pubkey(), &state, true)], &[]));
    let intents = take_intents();
    assert_eq!(intents.len(), 2);
    assert_eq!(intents[0].data, oracle::intent_data(1, false));
    assert_eq!(intents[1].data, oracle::intent_data(1, true));
    for i in &intents {
        assert_eq!(i.accounts, vec![(p.pubkey(), true, true), (MAGIC_CONTEXT_ID, false, true), (state, false, true)]);
    }

    // The validator settles on the base layer; the callback recreates the state.
    let snap = er.get_account(&state).unwrap();
    ok(validator.settle(&mut env.svm, &state, &PROGRAM_ID, snap.data.clone(), snap.lamports, 1, true, &stranger.pubkey()));
    let acc = env.svm.get_account(&state).unwrap();
    assert_eq!(acc.owner, PROGRAM_ID, "undelegated");
    assert_eq!(acc.data, snap.data);
    env.check();

    // Back on base: deposits resume and everyone withdraws everything.
    let carol_ata = env.ata(&carol.pubkey());
    token::mint_to(&mut env.svm, &env.minter, &env.mint, &carol_ata, 5);
    ok(env.deposit(&carol, 2, 5));
    for (kp, slot) in [(&alice, 0u8), (&bob, 1), (&carol, 2)] {
        let bal = env.read().slots[slot as usize].1;
        ok(env.withdraw(kp, slot, bal));
    }
    assert_eq!(env.vault_amount(), 0, "every token went back out");
    assert_eq!(env.read().total(), 0);
    let held: Vec<u64> = [&alice, &bob, &carol].iter().map(|k| token::amount(&env.svm, &env.ata(&k.pubkey()))).collect();
    assert_eq!(held, [100 + 870, 250, 480 + 5], "withdrawn amounts follow the ER-moved ledger");
    assert_eq!(held.iter().sum::<u64>(), 1_705, "tokens conserved across users");

    // Delegating again works after a full round trip.
    ok(env.exec(&alice, vault::delegate(&alice.pubkey(), &state, 1_000, None)));
    assert_eq!(env.svm.get_account(&state).unwrap().owner, DLP_ID);
}
