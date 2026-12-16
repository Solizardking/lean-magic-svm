//! Counter lifecycle against the real delegation program: init → delegate → ER increments →
//! commit → commit+undelegate → validator settles on base → undelegate callback.

use magic_svm_test::*;
use solana_address::Address;
use solana_signer::Signer;

fn seeds_of(n: usize) -> Vec<Vec<u8>> {
    let all: [&[u8]; 4] = [b"counter", &[7u8; 32], b"x", b"fourth-seed"];
    all[..n].iter().map(|s| s.to_vec()).collect()
}

/// Delegate a fresh counter with `n` seeds; returns (base, payer, counter, rent payer = payer).
fn delegated_counter(n: usize, cfm: u32, validator: Option<Address>) -> (litesvm::LiteSVM, solana_keypair::Keypair, Address) {
    let mut base = base_layer();
    let payer = funded(&mut base);
    let seeds = seeds_of(n);
    let (counter, bump) = counter::address(&seeds);
    ok(send(&mut base, &payer, &[counter::init(&payer.pubkey(), &seeds)], &[]));
    ok(send(&mut base, &payer, &[counter::increment(&counter)], &[]));
    let acc = base.get_account(&counter).unwrap();
    assert_eq!(acc.owner, COUNTER_ID);
    assert_eq!(acc.data.len(), counter::SIZE);
    assert_eq!(acc.data[8], bump);
    assert_eq!(counter::count(&base, &counter), 1);

    let before = base.get_account(&payer.pubkey()).unwrap().lamports;
    let meta = ok(send(&mut base, &payer, &[counter::delegate(&payer.pubkey(), &counter, cfm, validator)], &[]));
    let acc = base.get_account(&counter).unwrap();
    assert_eq!(acc.owner, DLP_ID, "counter owned by the delegation program");
    assert_eq!(acc.data.len(), counter::SIZE);
    assert_eq!(counter::count(&base, &counter), 1, "delegated data keeps the state");
    let buffer = pda(&[b"buffer", counter.as_ref()], &COUNTER_ID).0;
    let buf = base.get_account(&buffer);
    assert!(buf.as_ref().is_none_or(|b| b.lamports == 0 && b.data.is_empty()), "buffer closed: {buf:?}");
    assert!(base.get_account(&payer.pubkey()).unwrap().lamports < before, "payer paid fees + rent");
    let _ = meta;
    (base, payer, counter)
}

#[test]
fn delegate_every_seed_arity_and_validator() {
    for n in 1..=4 {
        for validator in [None, Some(Address::new_unique())] {
            let cfm = 1000 * n as u32;
            let (base, _, counter) = delegated_counter(n, cfm, validator);
            // Delegation record: [8 disc][authority 32][owner 32][delegation_slot u64][lamports u64][commit_frequency_ms u64]
            let rec = base.get_account(&dlp_api::pda::delegation_record_pda_from_delegated_account(&counter)).unwrap();
            assert_eq!(rec.owner, DLP_ID);
            let authority = Address::try_from(&rec.data[8..40]).unwrap();
            let owner = Address::try_from(&rec.data[40..72]).unwrap();
            assert_eq!(owner, COUNTER_ID);
            if let Some(v) = validator {
                assert_eq!(authority, v, "validator recorded for n={n}");
            }
            let freq = u64::from_le_bytes(rec.data[88..96].try_into().unwrap());
            assert_eq!(freq, cfm as u64, "commit frequency for n={n}");
            // Metadata stores the seeds the callback will receive.
            let meta = base.get_account(&dlp_api::pda::delegation_metadata_pda_from_delegated_account(&counter)).unwrap();
            let seeds = seeds_of(n);
            let encoded = borsh::to_vec(&seeds).unwrap();
            assert!(meta.data.windows(encoded.len()).any(|w| w == encoded.as_slice()), "seeds in metadata for n={n}");
        }
    }
}

#[test]
fn full_lifecycle_with_real_delegation_program() {
    let mut base = base_layer();
    let validator = Validator::new(&mut base);
    let payer = funded(&mut base);
    let seeds = seeds_of(2);
    let (counter, _) = counter::address(&seeds);
    ok(send(&mut base, &payer, &[counter::init(&payer.pubkey(), &seeds)], &[]));
    ok(send(&mut base, &payer, &[counter::delegate(&payer.pubkey(), &counter, u32::MAX, Some(validator.pubkey()))], &[]));

    // Base layer: the counter is no longer the program's.
    assert!(matches!(ix_err(send(&mut base, &payer, &[counter::increment(&counter)], &[])), solana_instruction::error::InstructionError::IllegalOwner));

    // ER: clone, increment, commit.
    let mut er = er_layer();
    clone_account(&base, &mut er, &counter, &COUNTER_ID);
    let er_payer = funded(&mut er);
    for _ in 0..3 {
        ok(send(&mut er, &er_payer, &[counter::increment(&counter)], &[]));
    }
    assert_eq!(counter::count(&er, &counter), 3);
    take_intents();
    ok(send(&mut er, &er_payer, &[counter::commit(&er_payer.pubkey(), &[counter], false)], &[]));
    let intents = take_intents();
    assert_eq!(intents.len(), 1);
    assert_eq!(intents[0].data, oracle::intent_data(1, false));
    assert_eq!(
        intents[0].accounts,
        vec![(er_payer.pubkey(), true, true), (MAGIC_CONTEXT_ID, false, true), (counter, false, true)]
    );

    // Validator commits (no undelegation) on base.
    let er_acc = er.get_account(&counter).unwrap();
    ok(validator.settle(&mut base, &counter, &COUNTER_ID, er_acc.data.clone(), er_acc.lamports, 1, false, &payer.pubkey()));
    assert_eq!(counter::count(&base, &counter), 3);
    assert_eq!(base.get_account(&counter).unwrap().owner, DLP_ID);

    // ER: one more increment, then commit + undelegate.
    ok(send(&mut er, &er_payer, &[counter::increment(&counter)], &[]));
    ok(send(&mut er, &er_payer, &[counter::commit(&er_payer.pubkey(), &[counter], true)], &[]));
    let intents = take_intents();
    assert_eq!(intents[0].data, oracle::intent_data(1, true));

    // Validator commits + undelegates; the delegation program calls the counter's callback.
    let er_acc = er.get_account(&counter).unwrap();
    let meta = ok(validator.settle(&mut base, &counter, &COUNTER_ID, er_acc.data.clone(), er_acc.lamports, 2, true, &payer.pubkey()));
    let acc = base.get_account(&counter).unwrap();
    assert_eq!(acc.owner, COUNTER_ID, "counter back with the program\n{}", meta.logs.join("\n"));
    assert_eq!(acc.data, er_acc.data, "recreated data equals committed data");
    assert_eq!(counter::count(&base, &counter), 4);
    // Usable on base again.
    ok(send(&mut base, &payer, &[counter::increment(&counter)], &[]));
    assert_eq!(counter::count(&base, &counter), 5);
}
