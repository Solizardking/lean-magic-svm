//! Adversarial cases for the MagicSVM access rules, driven through the counter example.

use litesvm::LiteSVM;
use magic_svm_test::*;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::error::InstructionError as E;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

fn seeds_of(n: usize) -> Vec<Vec<u8>> {
    let all: [&[u8]; 4] = [b"counter", &[9u8; 32], b"y", b"fourth"];
    all[..n].iter().map(|s| s.to_vec()).collect()
}

fn counter_data(seeds: &[Vec<u8>], count: u64) -> Vec<u8> {
    let mut data = vec![0u8; counter::SIZE];
    data[0..8].copy_from_slice(&count.to_le_bytes());
    data[8] = counter::address(seeds).1;
    data[9..142].copy_from_slice(&counter::init_data(seeds)[1..134]);
    data
}

fn initialized(n: usize) -> (LiteSVM, Keypair, Address) {
    let mut base = base_layer();
    let payer = funded(&mut base);
    let seeds = seeds_of(n);
    ok(send(&mut base, &payer, &[counter::init(&payer.pubkey(), &seeds)], &[]));
    (base, payer, counter::address(&seeds).0)
}

/// ER layer holding `k` delegated counters (as the ER would clone them).
fn er_with_counters(k: usize) -> (LiteSVM, Keypair, Vec<Address>) {
    let mut er = er_layer();
    let payer = funded(&mut er);
    let counters = (0..k)
        .map(|i| {
            let seeds = vec![b"counter".to_vec(), vec![i as u8]];
            let key = counter::address(&seeds).0;
            let acc = Account { lamports: LAMPORTS_PER_SOL, data: counter_data(&seeds, i as u64), owner: COUNTER_ID, ..Default::default() };
            er.set_account(key, acc).unwrap();
            key
        })
        .collect();
    (er, payer, counters)
}

/// A forged undelegate buffer for `counter`: canonical key, owned by the delegation program.
fn plant_buffer(svm: &mut LiteSVM, counter: &Address, data: Vec<u8>) -> Address {
    let buffer = dlp_api::pda::undelegate_buffer_pda_from_delegated_account(counter);
    svm.set_account(buffer, Account { lamports: LAMPORTS_PER_SOL, data, owner: DLP_ID, ..Default::default() }).unwrap();
    buffer
}

fn with_data(mut ix: Instruction, data: Vec<u8>) -> Instruction {
    ix.data = data;
    ix
}

/// Every non-first slot of `ix` replaced by a copy of the previous slot must be rejected.
fn assert_dups_rejected(svm: &mut LiteSVM, payer: &Keypair, ix: &Instruction, fake_signers: &[Address]) {
    for j in 1..ix.accounts.len() {
        let mut dup = ix.clone();
        dup.accounts[j] = dup.accounts[j - 1].clone();
        let err = ix_err(send(svm, payer, &[dup], fake_signers));
        assert_eq!(err, E::InvalidAccountData, "duplicate in slot {j} of op {}", ix.data[0]);
    }
}

#[test]
fn direct_callback_recreates_counter_only_for_canonical_signed_buffer() {
    let mut base = base_layer();
    let payer = funded(&mut base);
    let seeds = seeds_of(2);
    let counter = counter::address(&seeds).0;
    let data = counter_data(&seeds, 41);
    let buffer = plant_buffer(&mut base, &counter, data.clone());
    let cb = counter::callback(&counter, &buffer, &payer.pubkey(), &seeds);

    // Not signer.
    let mut unsigned = cb.clone();
    unsigned.accounts[1].is_signer = false;
    assert_eq!(ix_err(send(&mut base, &payer, &[unsigned], &[])), E::MissingRequiredSignature);

    // Wrong owner.
    base.set_account(buffer, Account { lamports: LAMPORTS_PER_SOL, data: data.clone(), owner: SYSTEM_ID, ..Default::default() }).unwrap();
    assert_eq!(ix_err(send(&mut base, &payer, std::slice::from_ref(&cb), &[buffer])), E::IllegalOwner);

    // Wrong key (owned by the delegation program, signed, but not the canonical PDA).
    let fake = Address::new_unique();
    base.set_account(fake, Account { lamports: LAMPORTS_PER_SOL, data: data.clone(), owner: DLP_ID, ..Default::default() }).unwrap();
    let forged = counter::callback(&counter, &fake, &payer.pubkey(), &seeds);
    assert_eq!(ix_err(send(&mut base, &payer, &[forged], &[fake])), E::InvalidSeeds);

    // Fake system program.
    plant_buffer(&mut base, &counter, data.clone());
    let mut fake_sys = cb.clone();
    fake_sys.accounts[3].pubkey = Address::new_unique();
    assert_eq!(ix_err(send(&mut base, &payer, &[fake_sys], &[buffer])), E::IncorrectProgramId);

    // Malformed seed lists.
    let mut trailing = oracle::callback_data(&seeds);
    trailing.push(0);
    let long_seed = vec![b"counter".to_vec(), vec![1u8; 33]];
    let cases: [(Vec<u8>, E); 5] = [
        (trailing, E::InvalidInstructionData),
        (oracle::callback_data(&[]), E::InvalidInstructionData),
        (oracle::callback_data(&seeds_of(4)), E::InvalidInstructionData),
        (oracle::callback_data(&long_seed), E::MaxSeedLengthExceeded),
        (oracle::callback_data(&seeds_of(3)), E::InvalidSeeds),
    ];
    for (data, want) in cases {
        assert_eq!(ix_err(send(&mut base, &payer, &[with_data(cb.clone(), data)], &[buffer])), want);
    }
    assert!(base.get_account(&counter).is_none_or(|a| a.lamports == 0));

    assert_dups_rejected(&mut base, &payer, &cb, &[buffer]);

    // Happy path: canonical, signed, delegation-owned buffer.
    ok(send(&mut base, &payer, &[cb], &[buffer]));
    let acc = base.get_account(&counter).unwrap();
    assert_eq!(acc.owner, COUNTER_ID);
    assert_eq!(acc.data, data);
    assert_eq!(acc.lamports, base.minimum_balance_for_rent_exemption(counter::SIZE));
}

#[test]
fn oversized_buffer_fails_cleanly() {
    let mut base = base_layer();
    let payer = funded(&mut base);
    let seeds = seeds_of(1);
    let counter = counter::address(&seeds).0;
    for len in [10_241, counter::SIZE + 1] {
        let buffer = plant_buffer(&mut base, &counter, vec![7; len]);
        let cb = counter::callback(&counter, &buffer, &payer.pubkey(), &seeds);
        assert_eq!(ix_err(send(&mut base, &payer, &[cb], &[buffer])), E::InvalidAccountData, "len {len}");
        assert!(base.get_account(&counter).is_none_or(|a| a.lamports == 0 && a.data.is_empty()));
        assert_eq!(base.get_account(&buffer).unwrap().data.len(), len, "buffer untouched");
    }
}

#[test]
fn four_seed_counter_cannot_be_undelegated() {
    let (mut base, payer, counter) = initialized(4);
    let validator = Validator::new(&mut base);
    ok(send(&mut base, &payer, &[counter::delegate(&payer.pubkey(), &counter, u32::MAX, Some(validator.pubkey()))], &[]));
    let acc = base.get_account(&counter).unwrap();
    assert!(validator.settle(&mut base, &counter, &COUNTER_ID, acc.data.clone(), acc.lamports, 1, true, &payer.pubkey()).is_err());
    assert_eq!(base.get_account(&counter).unwrap().owner, DLP_ID, "still delegated");
    // Committing without undelegation still works.
    ok(validator.settle(&mut base, &counter, &COUNTER_ID, acc.data, acc.lamports, 1, false, &payer.pubkey()));
}

#[test]
fn delegate_rejects_bad_accounts() {
    let (mut base, payer, counter) = initialized(2);
    let ix = counter::delegate(&payer.pubkey(), &counter, 500, None);

    // Payer must sign (any signer will do; the fee payer is someone else).
    let other = funded(&mut base);
    let mut unsigned = counter::delegate(&other.pubkey(), &counter, 500, None);
    unsigned.accounts[0].is_signer = false;
    assert_eq!(ix_err(send(&mut base, &payer, &[unsigned], &[])), E::MissingRequiredSignature);

    // Fake owner program / system program / delegation program, and a wrong buffer key.
    for (slot, want) in [(2, E::IncorrectProgramId), (3, E::InvalidSeeds), (6, E::IncorrectProgramId), (7, E::IncorrectProgramId)] {
        let mut bad = ix.clone();
        bad.accounts[slot].pubkey = Address::new_unique();
        assert_eq!(ix_err(send(&mut base, &payer, &[bad], &[])), want, "slot {slot}");
    }

    assert_dups_rejected(&mut base, &payer, &ix, &[]);

    // Counter account of the wrong size.
    let mut acc = base.get_account(&counter).unwrap();
    acc.data.push(0);
    let wrong_size = Address::new_unique();
    base.set_account(wrong_size, acc).unwrap();
    let bad = counter::delegate(&payer.pubkey(), &wrong_size, 500, None);
    assert_eq!(ix_err(send(&mut base, &payer, &[bad], &[])), E::InvalidAccountData);

    // Bad instruction data.
    for data in [vec![2, 0, 0, 0, 0, 2], vec![2, 0, 0, 0, 0, 1, 7], vec![2, 0, 0]] {
        assert_eq!(ix_err(send(&mut base, &payer, &[with_data(ix.clone(), data)], &[])), E::InvalidInstructionData);
    }
    assert_eq!(base.get_account(&counter).unwrap().owner, COUNTER_ID, "nothing delegated");
}

#[test]
fn prefunded_buffer_does_not_block_delegate() {
    let griefing = 3 * LAMPORTS_PER_SOL;
    let mut balances = Vec::new();
    for prefund in [0, griefing] {
        let (mut base, payer, counter) = initialized(1);
        let buffer = pda(&[b"buffer", counter.as_ref()], &COUNTER_ID).0;
        if prefund > 0 {
            base.airdrop(&buffer, prefund).unwrap();
        }
        ok(send(&mut base, &payer, &[counter::delegate(&payer.pubkey(), &counter, 0, None)], &[]));
        assert_eq!(base.get_account(&counter).unwrap().owner, DLP_ID);
        assert!(base.get_account(&buffer).is_none_or(|b| b.lamports == 0 && b.data.is_empty()));
        balances.push(base.get_account(&payer.pubkey()).unwrap().lamports);
    }
    assert_eq!(balances[1] - balances[0], griefing, "pre-funded lamports end up with the payer");
}

#[test]
fn commit_multiple_counters_matches_oracle() {
    for k in 1..=3 {
        for undelegate in [false, true] {
            let (mut er, payer, counters) = er_with_counters(k);
            take_intents();
            ok(send(&mut er, &payer, &[counter::commit(&payer.pubkey(), &counters, undelegate)], &[]));
            let intents = take_intents();
            assert_eq!(intents.len(), 1);
            assert_eq!(intents[0].data, oracle::intent_data(k as u8, undelegate), "k={k} undelegate={undelegate}");
            let mut metas = vec![(payer.pubkey(), true, true), (MAGIC_CONTEXT_ID, false, true)];
            metas.extend(counters.iter().map(|c| (*c, false, true)));
            assert_eq!(intents[0].accounts, metas);
        }
    }
}

#[test]
#[allow(deprecated)] // the program returns ProgramError::NotEnoughAccountKeys
fn commit_rejects_bad_accounts() {
    let (mut er, payer, counters) = er_with_counters(3);
    let ix = counter::commit(&payer.pubkey(), &counters, true);

    let other = funded(&mut er);
    let mut unsigned = counter::commit(&other.pubkey(), &counters, true);
    unsigned.accounts[0].is_signer = false;
    assert_eq!(ix_err(send(&mut er, &payer, &[unsigned], &[])), E::MissingRequiredSignature);

    for (slot, want) in [(1, E::IncorrectProgramId), (2, E::InvalidAccountData)] {
        let mut bad = ix.clone();
        bad.accounts[slot].pubkey = Address::new_unique();
        assert_eq!(ix_err(send(&mut er, &payer, &[bad], &[])), want, "slot {slot}");
    }

    let mut four = ix.clone();
    four.accounts.push(AccountMeta::new(Address::new_unique(), false));
    assert_eq!(ix_err(send(&mut er, &payer, &[four], &[])), E::InvalidArgument);
    let mut none = ix.clone();
    none.accounts.truncate(3);
    assert_eq!(ix_err(send(&mut er, &payer, &[none], &[])), E::NotEnoughAccountKeys);

    assert_dups_rejected(&mut er, &payer, &ix, &[]);
    assert!(take_intents().is_empty());
}

#[test]
fn init_and_increment_rules() {
    let mut base = base_layer();
    let payer = funded(&mut base);
    let seeds = seeds_of(3);
    let ix = counter::init(&payer.pubkey(), &seeds);

    let mut wrong_key = ix.clone();
    wrong_key.accounts[1].pubkey = counter::address(&seeds_of(2)).0;
    assert_eq!(ix_err(send(&mut base, &payer, &[wrong_key], &[])), E::InvalidSeeds);
    let mut fake_sys = ix.clone();
    fake_sys.accounts[2].pubkey = Address::new_unique();
    assert_eq!(ix_err(send(&mut base, &payer, &[fake_sys], &[])), E::IncorrectProgramId);
    assert_dups_rejected(&mut base, &payer, &ix, &[]);

    // Lamports pre-funded at the counter address do not block init.
    let counter = counter::address(&seeds).0;
    base.set_account(counter, Account { lamports: 12345, ..Default::default() }).unwrap();
    ok(send(&mut base, &payer, std::slice::from_ref(&ix), &[]));
    let acc = base.get_account(&counter).unwrap();
    assert_eq!(acc.data, counter_data(&seeds, 0));
    assert!(acc.lamports >= base.minimum_balance_for_rent_exemption(counter::SIZE));
    assert_eq!(ix_err(send(&mut base, &payer, &[ix], &[])), E::AccountAlreadyInitialized);

    // Increment: only a writable, program-owned, correctly sized counter.
    let mut readonly = counter::increment(&counter);
    readonly.accounts[0].is_writable = false;
    assert_eq!(ix_err(send(&mut base, &payer, &[readonly], &[])), E::InvalidAccountData);
    let foreign = Address::new_unique();
    base.set_account(foreign, Account { lamports: LAMPORTS_PER_SOL, data: vec![0; counter::SIZE], owner: SYSTEM_ID, ..Default::default() }).unwrap();
    assert_eq!(ix_err(send(&mut base, &payer, &[counter::increment(&foreign)], &[])), E::IllegalOwner);
    ok(send(&mut base, &payer, &[counter::increment(&counter)], &[]));
    assert_eq!(counter::count(&base, &counter), 1);
}
