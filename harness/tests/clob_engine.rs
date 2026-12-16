//! CLOB engine on the base layer, for both example configs: init, deposit registration, matching,
//! STP, cancel, caps and the phase-02 adversarial cases. `Book` checks the invariants, per-asset
//! Σ(free + locked) conservation and vault backing after every successful instruction, and that
//! every failed one left the market and vaults unchanged. Vault-specific cases are in `vault_*`.

use magic_svm_test::clob::{self, Book, Config, ASK, BASE, BID, CONFIGS, DECIMALS, QUOTE};
use magic_svm_test::*;
use solana_account::Account;
use solana_instruction::error::InstructionError as E;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

fn book(cfg: Config) -> Book {
    Book::new(cfg, Keypair::new_from_array([0xA0; 32]))
}

#[test]
fn init_market_layout() {
    for cfg in CONFIGS {
        let b = book(cfg);
        let acc = b.svm.get_account(&b.market).unwrap();
        assert_eq!(acc.owner, cfg.program_id);
        assert_eq!(acc.data.len(), cfg.market_size());
        assert!(acc.lamports >= b.svm.minimum_balance_for_rent_exemption(cfg.market_size()));
        let m = b.read();
        assert!(m.initialized);
        assert_eq!(m.bump, cfg.market(&b.authority.pubkey()).1);
        assert_eq!(m.authority, b.authority.pubkey());
        assert_eq!((m.next_order_id, m.seq, m.num_traders), (1, 1, 0));
        assert_eq!(m.vault_bump, cfg.vault_authority(&b.market).1);
        assert_eq!((m.base_decimals, m.quote_decimals), (DECIMALS[0], DECIMALS[1]));
    }
}

#[test]
fn init_rejects_reinit_wrong_bump_and_wrong_address() {
    for cfg in CONFIGS {
        let mut b = book(cfg);
        let auth = b.authority.insecure_clone();
        let (mints, vaults) = (b.mints, b.vaults);
        assert_eq!(ix_err(send(&mut b.svm, &auth, &[cfg.init(&auth.pubkey(), mints, vaults)], &[])), E::AccountAlreadyInitialized);

        let payer = funded(&mut b.svm);
        let (market, _) = cfg.market(&payer.pubkey());
        let vaults = b.new_vaults(&market);
        let mut ix = cfg.init(&payer.pubkey(), mints, vaults);
        ix.data[1] = ix.data[1].wrapping_sub(1);
        assert_eq!(ix_err(send(&mut b.svm, &payer, &[ix], &[])), E::InvalidSeeds);
        // Another config's tag gives another address.
        let other = if cfg.name == "default" { clob::LARGE } else { clob::DEFAULT };
        let mut ix = cfg.init(&payer.pubkey(), mints, vaults);
        ix.accounts[1].pubkey = pda(&[&other.tag, payer.pubkey().as_ref()], &cfg.program_id).0;
        assert_eq!(ix_err(send(&mut b.svm, &payer, &[ix], &[])), E::InvalidSeeds);
        // Pre-funded market address still initializes.
        b.svm.airdrop(&market, LAMPORTS_PER_SOL / 100).unwrap();
        ok(send(&mut b.svm, &payer, &[cfg.init(&payer.pubkey(), mints, vaults)], &[]));
        assert_eq!(b.svm.get_account(&market).unwrap().data.len(), cfg.market_size());
    }
}

#[test]
fn deposit_registers_trader_once_and_credits_free() {
    for cfg in CONFIGS {
        let mut b = book(cfg);
        let alice = b.trader(1, 100, 1000);
        b.deposit(&alice, 5, 7); // existing trader is credited, not re-registered
        let m = b.read();
        assert_eq!(m.num_traders, 1);
        let t = m.trader(&alice.pubkey());
        assert_eq!((t.base_free, t.quote_free, t.base_locked, t.quote_locked), (105, 1007, 0, 0));
        // The authority is an ordinary trader: it registers itself by depositing.
        let auth = b.authority.insecure_clone();
        b.fund(&auth.pubkey(), QUOTE, 0);
        b.deposit(&auth, 1, 0);
        assert_eq!(b.read().num_traders, 2);

        // Unsigned trader.
        let mut ix = b.deposit_ix(&alice.pubkey(), BASE, 1);
        ix.accounts[0].is_signer = false;
        assert_eq!(ix_err(b.exec(&auth, ix)), E::MissingRequiredSignature);
        // Trader slot duplicating the market (index 1).
        let mut ix = b.deposit_ix(&alice.pubkey(), BASE, 1);
        ix.accounts[0] = solana_instruction::AccountMeta::new_readonly(b.market, false);
        assert_eq!(ix_err(b.exec(&alice, ix)), E::InvalidAccountData);
        // The phase-02 authority ledger credit (op 1) is gone.
        let ix = Instruction::new_with_bytes(cfg.program_id, &[1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
            vec![AccountMeta::new_readonly(auth.pubkey(), true), AccountMeta::new(b.market, false), AccountMeta::new_readonly(alice.pubkey(), false)]);
        assert_eq!(ix_err(b.exec(&auth, ix)), E::InvalidInstructionData);
    }
}

#[test]
fn trader_cap() {
    for cfg in CONFIGS {
        let mut b = book(cfg);
        let traders: Vec<Keypair> = (0..cfg.max_traders).map(|i| b.trader(i as u8 + 1, 1, 1)).collect();
        assert_eq!(b.read().num_traders as usize, cfg.max_traders);
        let extra = funded(&mut b.svm);
        b.fund(&extra.pubkey(), BASE, 1);
        assert_eq!(ix_err(b.deposit_tokens(&extra, BASE, 1)), E::AccountDataTooSmall);
        // Registered traders still deposit when the table is full.
        b.deposit(&traders[0], 2, 0);
    }
}

#[test]
fn fill_at_maker_price_with_price_improvement() {
    for cfg in CONFIGS {
        let mut b = book(cfg);
        let maker = b.trader(1, 50, 0);
        let taker = b.trader(2, 0, 10_000);
        ok(b.place(&maker, ASK, 100, 10));
        ok(b.place(&taker, BID, 105, 4));
        let m = b.read();
        let (mk, tk) = (m.trader(&maker.pubkey()), m.trader(&taker.pubkey()));
        assert_eq!((mk.base_free, mk.base_locked, mk.quote_free), (40, 6, 400));
        // Taker locked 4 * 105, paid 4 * 100, got 4 * 5 back.
        assert_eq!((tk.base_free, tk.quote_free, tk.quote_locked), (4, 10_000 - 400, 0));
        assert_eq!((m.total_trades, m.total_base_vol, m.total_quote_vol), (1, 4, 400));
        assert_eq!((m.last_price, m.last_qty, m.last_side), (100, 4, BID));
        assert_eq!(m.orders.len(), 1);
        assert_eq!((m.orders[0].remaining, m.orders[0].orig_qty), (6, 10));

        // Ask taker sweeps the maker's bid at the bid's price; remainder rests.
        ok(b.place(&taker, BID, 90, 3));
        ok(b.place(&maker, ASK, 80, 5));
        let m = b.read();
        assert_eq!(m.last_price, 90);
        assert_eq!(m.trader(&maker.pubkey()).quote_free, 400 + 270);
        let rest: Vec<_> = m.orders.iter().map(|o| (o.side, o.price, o.remaining)).collect();
        assert!(rest.contains(&(ASK, 80, 2)) && rest.contains(&(ASK, 100, 6)), "{rest:?}");
    }
}

#[test]
fn price_time_priority() {
    for cfg in CONFIGS {
        let mut b = book(cfg);
        let a = b.trader(1, 100, 0);
        let c = b.trader(2, 100, 0);
        let taker = b.trader(3, 0, 100_000);
        ok(b.place(&a, ASK, 101, 5)); // id 1
        ok(b.place(&c, ASK, 100, 5)); // id 2: better price
        ok(b.place(&a, ASK, 100, 5)); // id 3: same price, later
        ok(b.place(&taker, BID, 101, 7));
        let m = b.read();
        let left: Vec<_> = m.orders.iter().map(|o| (o.order_id, o.remaining)).collect();
        assert_eq!(left.len(), 2);
        assert!(left.contains(&(1, 5)) && left.contains(&(3, 3)), "id 2 then id 3 filled: {left:?}");
    }
}

#[test]
fn self_trade_prevention_cancels_maker() {
    for cfg in CONFIGS {
        let mut b = book(cfg);
        let t = b.trader(1, 100, 10_000);
        let other = b.trader(2, 100, 10_000);
        ok(b.place(&t, ASK, 100, 5));
        ok(b.place(&other, ASK, 102, 5));
        ok(b.place(&t, BID, 101, 3)); // crosses own ask only: maker cancelled, bid rests
        let m = b.read();
        assert_eq!(m.total_trades, 0);
        assert_eq!(m.trader(&t.pubkey()).base_locked, 0, "own ask unlocked");
        assert_eq!(m.best_bid(), Some(101));
        assert_eq!(m.best_ask(), Some(102));
        // Crossing both own and others' orders: own cancelled, others filled.
        ok(b.place(&t, ASK, 100, 5));
        ok(b.place(&t, BID, 102, 7));
        let m = b.read();
        assert_eq!(m.total_trades, 1);
        assert_eq!(m.trader(&other.pubkey()).base_locked, 0);
        assert_eq!(m.best_ask(), None);
    }
}

#[test]
fn cancel_rules() {
    for cfg in CONFIGS {
        let mut b = book(cfg);
        let t = b.trader(1, 100, 10_000);
        let other = b.trader(2, 100, 10_000);
        ok(b.place(&t, BID, 50, 10)); // id 1
        assert_eq!(ix_err(b.cancel(&other, 1)), E::MissingRequiredSignature, "someone else's order");
        assert_eq!(ix_err(b.cancel(&t, 99)), E::InvalidArgument, "unknown id");
        let stranger = funded(&mut b.svm);
        assert_eq!(ix_err(b.cancel(&stranger, 1)), E::UninitializedAccount, "unregistered trader");
        let mut ix = cfg.cancel(&t.pubkey(), &b.market, 1);
        ix.accounts[0].is_signer = false;
        assert_eq!(ix_err(b.exec(&other, ix)), E::MissingRequiredSignature, "non-signer");
        ok(b.cancel(&t, 1));
        assert_eq!(b.read().trader(&t.pubkey()).quote_free, 10_000);
        assert_eq!(ix_err(b.cancel(&t, 1)), E::InvalidArgument, "already cancelled");
    }
}

#[test]
fn per_trader_and_book_caps() {
    for cfg in CONFIGS {
        let mut b = book(cfg);
        let per = cfg.max_orders_per_trader;
        // traders[0] hits the per-trader cap, the rest fill the book; the last one stays idle.
        let traders: Vec<Keypair> =
            (0..=cfg.max_orders.div_ceil(per)).map(|i| b.trader(i as u8 + 1, 1_000, 1_000_000)).collect();
        // Per-trader cap: a fully unfilled order beyond it is rejected.
        for i in 0..per {
            ok(b.place(&traders[0], BID, 10 + i as u64, 1));
        }
        assert_eq!(ix_err(b.place(&traders[0], BID, 9, 1)), E::AccountDataTooSmall);
        // Fill the book with resting bids.
        let mut n = per;
        for t in &traders[1..] {
            for _ in 0..per.min(cfg.max_orders - n) {
                ok(b.place(t, BID, 5, 1));
                n += 1;
            }
        }
        assert_eq!(b.read().orders.len(), cfg.max_orders);
        let idle = &traders[traders.len() - 1];
        assert_eq!(ix_err(b.place(idle, ASK, 1_000, 1)), E::AccountDataTooSmall, "book full, unfilled");
        // Crossing at the per-trader cap: partly filled, remainder refunded (it cannot rest).
        let seller = &traders[1];
        let before = b.read().trader(&seller.pubkey()).clone();
        ok(b.place(seller, ASK, 10, 3 + per as u64));
        let m = b.read();
        let after = m.trader(&seller.pubkey());
        assert_eq!(after.base_locked, before.base_locked, "remainder unlocked");
        assert!(after.base_free < before.base_free);
        assert_eq!(m.total_trades as usize, per, "filled against traders[0]'s bids only");
    }
}

#[test]
#[allow(deprecated)] // the program returns ProgramError::NotEnoughAccountKeys
fn place_rejects_bad_arguments() {
    for cfg in CONFIGS {
        let mut b = book(cfg);
        let t = b.trader(1, 100, 1_000);
        assert_eq!(ix_err(b.place(&t, 2, 10, 1)), E::InvalidArgument, "side 2");
        assert_eq!(ix_err(b.place(&t, BID, 0, 1)), E::InvalidArgument, "zero price");
        assert_eq!(ix_err(b.place(&t, ASK, 10, 0)), E::InvalidArgument, "zero qty");
        assert_eq!(ix_err(b.place(&t, BID, u64::MAX, 2)), E::ArithmeticOverflow, "notional overflow");
        assert_eq!(ix_err(b.place(&t, BID, 1_001, 1)), E::InsufficientFunds);
        assert_eq!(ix_err(b.place(&t, ASK, 1, 101)), E::InsufficientFunds);
        let stranger = funded(&mut b.svm);
        assert_eq!(ix_err(b.place(&stranger, BID, 1, 1)), E::UninitializedAccount);
        let mut ix = cfg.place(&t.pubkey(), &b.market, BID, 1, 1);
        ix.data.truncate(17);
        assert_eq!(ix_err(b.exec(&t, ix)), E::InvalidInstructionData, "short data");
        let mut ix = cfg.place(&t.pubkey(), &b.market, BID, 1, 1);
        ix.accounts[0].is_signer = false;
        assert_eq!(ix_err(b.exec(&stranger, ix)), E::MissingRequiredSignature, "non-signer");
        let ix = Instruction::new_with_bytes(cfg.program_id, &[9], vec![AccountMeta::new(t.pubkey(), true)]);
        assert_eq!(ix_err(b.exec(&t, ix)), E::InvalidInstructionData, "unknown opcode");
        let ix = Instruction::new_with_bytes(cfg.program_id, &[2], vec![AccountMeta::new(t.pubkey(), true)]);
        assert_eq!(ix_err(b.exec(&t, ix)), E::NotEnoughAccountKeys);
    }
}

#[test]
fn market_account_attacks() {
    for cfg in CONFIGS {
        let mut b = book(cfg);
        let t = b.trader(1, 100, 1_000);
        let market = b.market;
        let mk = |b: &Book| b.svm.get_account(&market).unwrap();

        // Non-writable market.
        let mut ix = cfg.place(&t.pubkey(), &market, BID, 1, 1);
        ix.accounts[1].is_writable = false;
        assert_eq!(ix_err(b.exec(&t, ix)), E::InvalidAccountData);
        // Duplicate market slot (the trader passed twice).
        let mut ix = cfg.place(&t.pubkey(), &market, BID, 1, 1);
        ix.accounts[1] = AccountMeta::new(t.pubkey(), true);
        assert_eq!(ix_err(b.exec(&t, ix)), E::InvalidAccountData);

        // Wrong owner: an identical copy owned by someone else.
        let fake = Address::new_unique();
        b.svm.set_account(fake, Account { owner: Address::new_unique(), ..mk(&b) }).unwrap();
        assert_eq!(ix_err(b.exec(&t, cfg.place(&t.pubkey(), &fake, BID, 1, 1))), E::IllegalOwner);

        // numTraders corrupted above the cap.
        let mut acc = mk(&b);
        acc.data[48..56].copy_from_slice(&(cfg.max_traders as u64 + 1).to_le_bytes());
        b.svm.set_account(fake, Account { owner: cfg.program_id, ..acc }).unwrap();
        assert_eq!(ix_err(b.exec(&t, cfg.place(&t.pubkey(), &fake, BID, 1, 1))), E::InvalidAccountData);

        // Uninitialized market of the right size.
        let mut acc = mk(&b);
        acc.data[0] = 0;
        b.svm.set_account(fake, Account { owner: cfg.program_id, ..acc }).unwrap();
        assert_eq!(ix_err(b.exec(&t, cfg.place(&t.pubkey(), &fake, BID, 1, 1))), E::UninitializedAccount);
    }
}

#[test]
fn market_of_other_config_is_rejected() {
    for (a, bcfg) in [(clob::DEFAULT, clob::LARGE), (clob::LARGE, clob::DEFAULT)] {
        let mut ba = book(a);
        let t = ba.trader(1, 100, 1_000);
        let acc = ba.svm.get_account(&ba.market).unwrap();
        // Same bytes, handed to program B as if B owned it.
        let mut bb = book(bcfg);
        let ix = bcfg.deposit(&t.pubkey(), &ba.market, &bb.ata(&t.pubkey(), BASE), &bb.vaults[0], &bb.mints[0], BASE, 1);
        bb.svm.set_account(ba.market, solana_account::Account { owner: bcfg.program_id, ..acc }).unwrap();
        bb.svm.airdrop(&t.pubkey(), LAMPORTS_PER_SOL).unwrap();
        assert_eq!(ix_err(send(&mut bb.svm, &t, &[ix], &[])), E::InvalidAccountData, "{} market to {}", a.name, bcfg.name);
        let ix = bcfg.place(&t.pubkey(), &ba.market, BID, 1, 1);
        assert_eq!(ix_err(send(&mut bb.svm, &t, &[ix], &[])), E::InvalidAccountData);
    }
}
