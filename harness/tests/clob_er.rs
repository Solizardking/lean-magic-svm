//! CLOB ER lifecycle for both configs against the real delegation program: delegate → trade in
//! the ER simulation → commit → commit+undelegate → validator settles → undelegate callback
//! recreates the market on the base layer. Delegate and commit accept any signing payer
//! (ephemeral-rollups-sdk rules); register/deposit stays authority-only.

use magic_svm_test::clob::{Book, ASK, BID, CONFIGS};
use magic_svm_test::*;
use solana_address::Address;
use solana_instruction::error::InstructionError as E;
use solana_keypair::Keypair;
use solana_signer::Signer;

#[test]
fn full_er_lifecycle_any_signer() {
    for cfg in CONFIGS {
        let mut b = Book::new(cfg, Keypair::new_from_array([0xA0; 32]));
        let validator = Validator::new(&mut b.svm);
        let alice = b.trader(1, 1_000, 100_000);
        let bob = b.trader(2, 1_000, 100_000);
        ok(b.place(&alice, ASK, 100, 10));
        let market = b.market;
        let authority = b.authority.pubkey();

        // Any signer delegates (not the authority).
        let stranger = funded(&mut b.svm);
        let mut ix = cfg.delegate(&stranger.pubkey(), &market, Some(validator.pubkey()));
        ix.accounts[0].is_signer = false;
        assert_eq!(ix_err(send(&mut b.svm, &alice, &[ix], &[])), E::MissingRequiredSignature, "unsigned payer");
        let before = b.svm.get_account(&market).unwrap().data;
        ok(send(&mut b.svm, &stranger, &[cfg.delegate(&stranger.pubkey(), &market, Some(validator.pubkey()))], &[]));
        let acc = b.svm.get_account(&market).unwrap();
        assert_eq!(acc.owner, DLP_ID, "{}: market delegated", cfg.name);
        assert_eq!(acc.data, before, "delegated data unchanged");
        let rec = b.svm.get_account(&dlp_api::pda::delegation_record_pda_from_delegated_account(&market)).unwrap();
        assert_eq!(&rec.data[8..40], validator.pubkey().as_ref());
        assert_eq!(&rec.data[40..72], cfg.program_id.as_ref());
        let meta = b.svm.get_account(&dlp_api::pda::delegation_metadata_pda_from_delegated_account(&market)).unwrap();
        let seeds = borsh::to_vec(&cfg.seeds(&authority)).unwrap();
        assert!(meta.data.windows(seeds.len()).any(|w| w == seeds.as_slice()), "seeds [tag, authority] in metadata");
        // Base layer no longer accepts trades.
        assert_eq!(ix_err(send(&mut b.svm, &bob, &[cfg.place(&bob.pubkey(), &market, BID, 100, 1)], &[])), E::IllegalOwner);

        // ER: trade, checking invariants and conservation after every op.
        let mut er = Book { cfg, svm: cfg.er_layer(), authority: b.authority.insecure_clone(), market, expected: b.expected };
        clone_account(&b.svm, &mut er.svm, &market, &cfg.program_id);
        for kp in [&alice, &bob] {
            er.svm.airdrop(&kp.pubkey(), LAMPORTS_PER_SOL).unwrap();
        }
        ok(er.place(&bob, BID, 101, 4));
        ok(er.place(&bob, BID, 99, 5)); // id 2
        ok(er.place(&bob, BID, 98, 1)); // id 3
        ok(er.cancel(&bob, 3));
        ok(er.place(&alice, ASK, 99, 1));
        let m = er.read();
        assert_eq!((m.total_trades, m.total_base_vol), (2, 5));

        // Commit by a non-authority signer.
        take_intents();
        let er_payer = funded(&mut er.svm);
        let mut ix = cfg.commit(&er_payer.pubkey(), &market, false);
        ix.accounts[0].is_signer = false;
        assert_eq!(ix_err(send(&mut er.svm, &alice, &[ix], &[])), E::MissingRequiredSignature);
        ok(send(&mut er.svm, &er_payer, &[cfg.commit(&er_payer.pubkey(), &market, false)], &[]));
        let intents = take_intents();
        assert_eq!(intents.len(), 1);
        assert_eq!(intents[0].data, oracle::intent_data(1, false));
        assert_eq!(intents[0].accounts, vec![(er_payer.pubkey(), true, true), (MAGIC_CONTEXT_ID, false, true), (market, false, true)]);
        let snap = er.svm.get_account(&market).unwrap();
        ok(validator.settle(&mut b.svm, &market, &cfg.program_id, snap.data.clone(), snap.lamports, 1, false, &stranger.pubkey()));
        assert_eq!(b.svm.get_account(&market).unwrap().data, snap.data, "committed state on base");

        // More ER trading, then commit + undelegate by yet another signer.
        ok(er.place(&bob, BID, 100, 2));
        let other = funded(&mut er.svm);
        ok(send(&mut er.svm, &other, &[cfg.commit(&other.pubkey(), &market, true)], &[]));
        assert_eq!(take_intents()[0].data, oracle::intent_data(1, true));

        // Validator settles + undelegates: the delegation program calls the callback and
        // returns the delegation rent to whoever delegated.
        let snap = er.svm.get_account(&market).unwrap();
        let meta = ok(validator.settle(&mut b.svm, &market, &cfg.program_id, snap.data.clone(), snap.lamports, 2, true, &stranger.pubkey()));
        let acc = b.svm.get_account(&market).unwrap();
        assert_eq!(acc.owner, cfg.program_id, "market back with the program\n{}", meta.logs.join("\n"));
        assert_eq!(acc.data, snap.data, "recreated data equals committed data");

        // Base layer trading works again, and the ledger carried over.
        b.expected = er.expected;
        b.check();
        ok(b.place(&alice, ASK, 99, 1));
        let m = b.read();
        assert_eq!(m.total_trades, 4);
        assert_eq!(m.authority, authority);
    }
}

#[test]
fn delegate_and_commit_reject_bad_accounts() {
    for cfg in CONFIGS {
        let mut b = Book::new(cfg, Keypair::new_from_array([0xA1; 32]));
        let payer = funded(&mut b.svm);
        let market = b.market;
        // Wrong delegation program account.
        let mut ix = cfg.delegate(&payer.pubkey(), &market, None);
        ix.accounts[7].pubkey = SYSTEM_ID;
        assert_eq!(ix_err(b.exec(&payer, ix)), E::InvalidAccountData, "duplicate system program");
        let mut ix = cfg.delegate(&payer.pubkey(), &market, None);
        ix.accounts[7].pubkey = cfg.program_id;
        assert_eq!(ix_err(b.exec(&payer, ix)), E::InvalidAccountData, "duplicate owner program");
        // Wrong buffer address.
        let mut ix = cfg.delegate(&payer.pubkey(), &market, None);
        ix.accounts[3].pubkey = Address::new_unique();
        assert_eq!(ix_err(b.exec(&payer, ix)), E::InvalidSeeds);
        // Validator flag set but no key.
        let mut ix = cfg.delegate(&payer.pubkey(), &market, None);
        ix.data[1] = 1;
        assert_eq!(ix_err(b.exec(&payer, ix)), E::InvalidInstructionData);
        // Not a market of this program.
        let ix = cfg.delegate(&payer.pubkey(), &payer.pubkey(), None);
        assert_eq!(ix_err(send(&mut b.svm, &payer, &[ix], &[])), E::InvalidAccountData);

        // ER: commit needs the canonical Magic program / context and a valid market.
        let mut er = cfg.er_layer();
        clone_account(&b.svm, &mut er, &market, &cfg.program_id);
        let p = funded(&mut er);
        let mut ix = cfg.commit(&p.pubkey(), &market, false);
        ix.accounts[3].pubkey = Address::new_unique();
        assert_eq!(ix_err(send(&mut er, &p, &[ix], &[])), E::InvalidAccountData, "fake magic context");
        let mut ix = cfg.commit(&p.pubkey(), &market, true);
        ix.accounts[2].pubkey = SYSTEM_ID;
        assert_eq!(ix_err(send(&mut er, &p, &[ix], &[])), E::IncorrectProgramId, "fake magic program");
        let mut ix = cfg.commit(&p.pubkey(), &market, false);
        ix.accounts[1].is_writable = false;
        assert_eq!(ix_err(send(&mut er, &p, &[ix], &[])), E::InvalidAccountData, "read-only market");
        assert!(take_intents().is_empty());
    }
}

#[test]
fn forged_undelegate_callback_is_rejected() {
    for cfg in CONFIGS {
        let mut b = Book::new(cfg, Keypair::new_from_array([0xA2; 32]));
        let payer = funded(&mut b.svm);
        let market = b.market;
        let seeds = cfg.seeds(&b.authority.pubkey());
        // A buffer the delegation program does not own, forged as a signer.
        let buffer = pda(&[b"undelegate-buffer", market.as_ref()], &DLP_ID).0;
        b.svm.set_account(buffer, solana_account::Account { lamports: LAMPORTS_PER_SOL, data: vec![0; cfg.market_size()], ..Default::default() }).unwrap();
        let ix = solana_instruction::Instruction::new_with_bytes(
            cfg.program_id,
            &oracle::callback_data(&seeds),
            vec![
                solana_instruction::AccountMeta::new(market, false),
                solana_instruction::AccountMeta::new(buffer, true),
                solana_instruction::AccountMeta::new(payer.pubkey(), true),
                solana_instruction::AccountMeta::new_readonly(SYSTEM_ID, false),
            ],
        );
        assert_eq!(ix_err(b.exec(&payer, ix)), E::IllegalOwner);
    }
}
