//! Token custody lifecycle for both configs against the real SPL Token program (p-token, as
//! LiteSVM loads it) and the real delegation program: init over pre-created vaults → deposits by
//! several traders → base trading → withdrawals → delegate → ER trading (deposit / withdraw
//! rejected on both layers) → commit + undelegate → withdraw everything. `Book` asserts
//! `vault.amount == Σ ledger` after every instruction.

use magic_svm_test::clob::{Book, ASK, BASE, BID, CONFIGS, DECIMALS, QUOTE};
use magic_svm_test::*;
use solana_instruction::error::InstructionError as E;
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction_error::TransactionError;

#[test]
fn full_custody_lifecycle_through_delegation() {
    for cfg in CONFIGS {
        let mut b = Book::new(cfg, Keypair::new_from_array([0xA0; 32]));
        let market = b.market;
        let (vault_auth, _) = cfg.vault_authority(&market);
        for (i, vault) in b.vaults.iter().enumerate() {
            let acc = b.svm.get_account(vault).unwrap();
            assert_eq!(acc.owner, token::TOKEN_ID);
            assert_eq!(&acc.data[0..32], b.mints[i].as_ref(), "vault mint");
            assert_eq!(&acc.data[32..64], vault_auth.as_ref(), "vault token owner = vault authority PDA");
        }
        assert!(b.svm.get_account(&vault_auth).is_none_or(|a| a.data.is_empty() && a.owner == SYSTEM_ID), "PDA holds nothing");

        // Several traders deposit (alice base only, bob quote only, carol both).
        let alice = b.trader(1, 1_000, 0);
        let bob = b.trader(2, 0, 200_000);
        let carol = b.trader(3, 500, 50_000);
        assert_eq!(b.read().num_traders, 3);
        assert_eq!(b.vault_amounts(), (1_500, 250_000));
        assert_eq!(token::amount(&b.svm, &b.ata(&alice.pubkey(), BASE)), 0, "alice's tokens moved into the vault");

        // Base-layer trading, then withdrawals of what was earned.
        ok(b.place(&alice, ASK, 100, 10));
        ok(b.place(&bob, BID, 101, 4)); // fills 4 @100, bob gets 4 * 1 back
        let m = b.read();
        assert_eq!(m.trader(&bob.pubkey()).base_free, 4);
        assert_eq!(m.trader(&alice.pubkey()).quote_free, 400);
        ok(b.withdraw(&bob, BASE, 4));
        ok(b.withdraw(&alice, QUOTE, 400));
        assert_eq!(token::amount(&b.svm, &b.ata(&bob.pubkey(), BASE)), 4);
        assert_eq!(token::amount(&b.svm, &b.ata(&alice.pubkey(), QUOTE)), 400);
        assert_eq!(ix_err(b.withdraw(&alice, BASE, 991)), E::InsufficientFunds, "6 of alice's base is locked");

        // Any signer delegates; base deposits / withdrawals stop.
        let validator = Validator::new(&mut b.svm);
        let stranger = funded(&mut b.svm);
        ok(send(&mut b.svm, &stranger, &[cfg.delegate(&stranger.pubkey(), &market, Some(validator.pubkey()))], &[]));
        assert_eq!(b.svm.get_account(&market).unwrap().owner, DLP_ID);
        b.fund(&carol.pubkey(), BASE, 5);
        let ix = b.deposit_ix(&carol.pubkey(), BASE, 5);
        assert_eq!(ix_err(send(&mut b.svm, &carol, &[ix], &[])), E::IllegalOwner, "base deposit while delegated");
        let ix = b.withdraw_ix(&carol.pubkey(), QUOTE, 1);
        assert_eq!(ix_err(send(&mut b.svm, &carol, &[ix], &[])), E::IllegalOwner, "base withdraw while delegated");

        // ER: trading works; deposit / withdraw are rejected (vaults are not delegated).
        let mut er = b.to_er();
        for kp in [&alice, &bob, &carol] {
            er.svm.airdrop(&kp.pubkey(), LAMPORTS_PER_SOL).unwrap();
        }
        ok(er.place(&carol, BID, 100, 3)); // fills 3 more of alice's ask
        ok(er.place(&carol, ASK, 120, 50));
        for ix in [er.deposit_ix(&carol.pubkey(), BASE, 5), er.withdraw_ix(&carol.pubkey(), QUOTE, 1)] {
            let res = send_er(&mut er.svm, &carol, &[ix], &[market]);
            assert_eq!(res.unwrap_err().err, TransactionError::InvalidWritableAccount);
        }
        er.check();
        let p = funded(&mut er.svm);
        ok(send(&mut er.svm, &p, &[cfg.commit(&p.pubkey(), &market, true)], &[]));
        let snap = er.svm.get_account(&market).unwrap();
        ok(validator.settle(&mut b.svm, &market, &cfg.program_id, snap.data.clone(), snap.lamports, 1, true, &stranger.pubkey()));
        assert_eq!(b.svm.get_account(&market).unwrap().owner, cfg.program_id, "undelegated");
        assert_eq!(b.svm.get_account(&market).unwrap().data, snap.data);
        assert_eq!(b.expected, er.expected);
        b.check();

        // Back on base: the deposit now works, then everyone cancels and withdraws everything.
        ok(b.deposit_tokens(&carol, BASE, 5));
        let m = b.read();
        for o in &m.orders {
            let owner = m.traders[o.trader_idx as usize].owner;
            let kp = [&alice, &bob, &carol].into_iter().find(|k| k.pubkey() == owner).unwrap();
            ok(b.cancel(kp, o.order_id));
        }
        for kp in [&alice, &bob, &carol] {
            let t = b.read().trader(&kp.pubkey()).clone();
            assert_eq!((t.base_locked, t.quote_locked), (0, 0));
            for (asset, free) in [(BASE, t.base_free), (QUOTE, t.quote_free)] {
                if free > 0 {
                    ok(b.withdraw(kp, asset, free));
                }
            }
        }
        assert_eq!(b.vault_amounts(), (0, 0), "{}: every token went back out", cfg.name);
        let held: u64 = [&alice, &bob, &carol].iter().map(|k| token::amount(&b.svm, &b.ata(&k.pubkey(), BASE))).sum();
        assert_eq!(held, 1_505, "base tokens conserved across users");
        let held: u64 = [&alice, &bob, &carol].iter().map(|k| token::amount(&b.svm, &b.ata(&k.pubkey(), QUOTE))).sum();
        assert_eq!(held, 250_000, "quote tokens conserved across users");
        let m = b.read();
        assert_eq!((m.base_decimals, m.quote_decimals), (DECIMALS[0], DECIMALS[1]));
    }
}
