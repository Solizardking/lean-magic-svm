//! Phase-03 adversarial cases for SPL token custody, both configs, real SPL Token program.
//! Every rejected instruction must leave the market and both vaults byte-identical (`Book::exec`).

use magic_svm_test::clob::{Book, Config, ASK, BASE, CONFIGS, QUOTE};
use magic_svm_test::token::{self, TOKEN_2022_ID, TOKEN_ID};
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
const TOKEN_OWNER_MISMATCH: u32 = 4;

fn book(cfg: Config) -> Book {
    Book::new(cfg, Keypair::new_from_array([0xA0; 32]))
}

/// A fresh payer whose market does not exist yet, and its vault authority PDA.
fn new_payer(b: &mut Book) -> (Keypair, Address, Address) {
    let payer = funded(&mut b.svm);
    let market = b.cfg.market(&payer.pubkey()).0;
    let auth = b.cfg.vault_authority(&market).0;
    (payer, market, auth)
}

/// A classic token account of `mint` owned by `owner` (random key).
fn token_account(b: &mut Book, mint: &Address, owner: &Address) -> Address {
    let kp = Keypair::new();
    token::create_account(&mut b.svm, &b.minter, &kp, mint, owner, &TOKEN_ID);
    kp.pubkey()
}

/// Init a market for `payer` over `mints` / `vaults`; returns the error and checks nothing was created.
fn init_err(b: &mut Book, payer: &Keypair, market: &Address, mints: [Address; 2], vaults: [Address; 2]) -> E {
    let ix = b.cfg.init(&payer.pubkey(), mints, vaults);
    let err = ix_err(send(&mut b.svm, payer, &[ix], &[]));
    assert!(b.svm.get_account(market).is_none_or(|a| a.data.is_empty()), "market must not exist");
    err
}

#[test]
fn init_rejects_bad_vaults_and_mints() {
    for cfg in CONFIGS {
        let mut b = book(cfg);
        let (payer, market, auth) = new_payer(&mut b);
        let mints = b.mints;
        let good = [token_account(&mut b, &mints[0], &auth), token_account(&mut b, &mints[1], &auth)];

        // Wrong mint: the vaults swapped.
        assert_eq!(init_err(&mut b, &payer, &market, mints, [good[1], good[0]]), E::InvalidAccountData, "wrong mint");
        // Attacker-owned token account substituted for a vault.
        let attacker = Keypair::new();
        let theirs = token_account(&mut b, &mints[0], &attacker.pubkey());
        assert_eq!(init_err(&mut b, &payer, &market, mints, [theirs, good[1]]), E::IllegalOwner, "attacker vault");
        // A vault of another market (owned by that market's vault authority).
        let theirs = b.vaults[0];
        assert_eq!(init_err(&mut b, &payer, &market, mints, [theirs, good[1]]), E::IllegalOwner, "other market's vault");
        // Base and quote vault are the same account; base and quote mint are the same mint.
        assert_eq!(init_err(&mut b, &payer, &market, mints, [good[0], good[0]]), E::InvalidAccountData, "same vault");
        assert_eq!(init_err(&mut b, &payer, &market, [mints[0], mints[0]], [good[0], good[0]]), E::InvalidAccountData, "same mint");
        // A non-token account as mint.
        let wallet = funded(&mut b.svm).pubkey();
        assert_eq!(init_err(&mut b, &payer, &market, [wallet, mints[1]], good), E::IllegalOwner, "fake mint");

        // Vault with a close authority (created under a temporary owner, then handed to the PDA).
        let tmp = funded(&mut b.svm);
        let v = token_account(&mut b, &mints[0], &tmp.pubkey());
        token::set_authority(&mut b.svm, &tmp, &v, Some(&attacker.pubkey()), AuthorityType::CloseAccount);
        token::set_authority(&mut b.svm, &tmp, &v, Some(&auth), AuthorityType::AccountOwner);
        assert_eq!(init_err(&mut b, &payer, &market, mints, [v, good[1]]), E::InvalidAccountData, "close authority");

        // Vault with a delegate. SPL Token clears the delegate on an owner change and only the PDA
        // could approve, so this state is unreachable through the token program; inject it.
        let v = token_account(&mut b, &mints[0], &auth);
        let mut acc = b.svm.get_account(&v).unwrap();
        acc.data[72..76].copy_from_slice(&1u32.to_le_bytes());
        acc.data[76..108].copy_from_slice(attacker.pubkey().as_ref());
        b.svm.set_account(v, acc).unwrap();
        assert_eq!(init_err(&mut b, &payer, &market, mints, [v, good[1]]), E::InvalidAccountData, "delegate");

        // Frozen vault (mint with a freeze authority, account frozen by the real program).
        let freezer = funded(&mut b.svm);
        let fmint = Keypair::new();
        let ix = spl_token_interface::instruction::initialize_mint2(&TOKEN_ID, &fmint.pubkey(), &freezer.pubkey(), Some(&freezer.pubkey()), 6).unwrap();
        let rent = b.svm.minimum_balance_for_rent_exemption(token::MINT_LEN);
        let mut create = vec![0u8; 4];
        create.extend(rent.to_le_bytes());
        create.extend((token::MINT_LEN as u64).to_le_bytes());
        create.extend(TOKEN_ID.to_bytes());
        let create = Instruction::new_with_bytes(SYSTEM_ID, &create, vec![AccountMeta::new(freezer.pubkey(), true), AccountMeta::new(fmint.pubkey(), true)]);
        b.svm.expire_blockhash();
        let tx = solana_transaction::Transaction::new_signed_with_payer(&[create, ix], Some(&freezer.pubkey()), &[&freezer, &fmint], b.svm.latest_blockhash());
        ok(b.svm.send_transaction(tx));
        let v = token_account(&mut b, &fmint.pubkey(), &auth);
        let freeze = spl_token_interface::instruction::freeze_account(&TOKEN_ID, &v, &fmint.pubkey(), &freezer.pubkey(), &[]).unwrap();
        ok(send(&mut b.svm, &freezer, &[freeze], &[]));
        assert_eq!(init_err(&mut b, &payer, &market, [fmint.pubkey(), mints[1]], [v, good[1]]), E::InvalidAccountData, "frozen vault");

        // Token-2022 mint and vault.
        let m22 = Keypair::new();
        token::create_mint(&mut b.svm, &b.minter, &m22, &b.minter.pubkey(), 6, &TOKEN_2022_ID);
        let v22 = Keypair::new();
        token::create_account(&mut b.svm, &b.minter, &v22, &m22.pubkey(), &auth, &TOKEN_2022_ID);
        assert_eq!(init_err(&mut b, &payer, &market, [m22.pubkey(), mints[1]], [v22.pubkey(), good[1]]), E::IllegalOwner, "Token-2022 mint");
        assert_eq!(init_err(&mut b, &payer, &market, mints, [v22.pubkey(), good[1]]), E::IllegalOwner, "Token-2022 vault");

        // The good vaults still work.
        ok(send(&mut b.svm, &payer, &[cfg.init(&payer.pubkey(), mints, good)], &[]));
        let m = cfg.read(&b.svm, &market);
        assert_eq!((m.base_vault, m.quote_vault, m.base_mint, m.quote_mint), (good[0], good[1], mints[0], mints[1]));
    }
}

#[test]
#[allow(deprecated)] // the program returns ProgramError::NotEnoughAccountKeys
fn deposit_withdraw_reject_wrong_accounts() {
    for cfg in CONFIGS {
        let mut b = book(cfg);
        let t = b.trader(1, 1_000, 1_000);
        let tk = t.pubkey();
        b.fund(&tk, BASE, 100);
        let attacker = Keypair::new();
        let base_mint = b.mints[0];
        let rogue = token_account(&mut b, &base_mint, &attacker.pubkey());

        for withdraw in [false, true] {
            let ix = |b: &Book| if withdraw { b.withdraw_ix(&tk, BASE, 10) } else { b.deposit_ix(&tk, BASE, 10) };
            // Token-2022 and fake token programs.
            for prog in [TOKEN_2022_ID, SYSTEM_ID, cfg.program_id] {
                let mut i = ix(&b);
                i.accounts[5].pubkey = prog;
                assert_eq!(ix_err(b.exec(&t, i)), E::IncorrectProgramId, "token program {prog}");
            }
            // Vault not the market's: attacker account of the right mint, or the other asset's vault.
            let mut i = ix(&b);
            i.accounts[3].pubkey = rogue;
            assert_eq!(ix_err(b.exec(&t, i)), E::InvalidAccountData, "rogue vault");
            let mut i = ix(&b);
            i.accounts[3].pubkey = b.vaults[1];
            assert_eq!(ix_err(b.exec(&t, i)), E::InvalidAccountData, "other asset's vault");
            // Wrong mint.
            let mut i = ix(&b);
            i.accounts[4].pubkey = b.mints[1];
            assert_eq!(ix_err(b.exec(&t, i)), E::InvalidAccountData, "wrong mint");
            // Asset out of range, zero amount, short data, too few accounts.
            let mut i = ix(&b);
            i.data[1] = 2;
            assert_eq!(ix_err(b.exec(&t, i)), E::InvalidArgument, "asset 2");
            let mut i = ix(&b);
            i.data[2..10].copy_from_slice(&0u64.to_le_bytes());
            assert_eq!(ix_err(b.exec(&t, i)), E::InvalidArgument, "zero amount");
            let mut i = ix(&b);
            i.data.truncate(9);
            assert_eq!(ix_err(b.exec(&t, i)), E::InvalidInstructionData, "short data");
            let mut i = ix(&b);
            i.accounts.pop();
            assert_eq!(ix_err(b.exec(&t, i)), E::NotEnoughAccountKeys, "too few accounts");
            // Unsigned trader; read-only market; market copy owned by someone else.
            let mut i = ix(&b);
            i.accounts[0].is_signer = false;
            let payer = funded(&mut b.svm);
            assert_eq!(ix_err(b.exec(&payer, i)), E::MissingRequiredSignature, "unsigned");
            let mut i = ix(&b);
            i.accounts[1].is_writable = false;
            assert_eq!(ix_err(b.exec(&t, i)), E::InvalidAccountData, "read-only market");
            let fake = Address::new_unique();
            let acc = b.svm.get_account(&b.market).unwrap();
            b.svm.set_account(fake, Account { owner: Address::new_unique(), ..acc }).unwrap();
            let mut i = ix(&b);
            i.accounts[1].pubkey = fake;
            assert_eq!(ix_err(b.exec(&t, i)), E::IllegalOwner, "foreign market");
        }

        // Deposit from someone else's token account (the trader is not its owner or delegate).
        let victim = funded(&mut b.svm);
        let victim_ata = b.fund(&victim.pubkey(), BASE, 50);
        let mut i = b.deposit_ix(&tk, BASE, 10);
        i.accounts[2].pubkey = victim_ata;
        assert_eq!(ix_err(b.exec(&t, i)), E::Custom(TOKEN_OWNER_MISMATCH), "stolen source");
        // More than the trader holds.
        assert_eq!(ix_err(b.deposit_tokens(&t, BASE, 101)), E::Custom(TOKEN_INSUFFICIENT_FUNDS));
        // A delegate may deposit what it was approved for: the approval is the owner's consent.
        token::approve(&mut b.svm, &victim, &victim_ata, &tk, 20);
        let mut i = b.deposit_ix(&tk, BASE, 20);
        i.accounts[2].pubkey = victim_ata;
        ok(b.exec_transfer(&t, i, BASE, 20));

        // Withdraw with a wrong vault authority account: the CPI signer seeds do not match it.
        let mut i = b.withdraw_ix(&tk, BASE, 10);
        i.accounts[6].pubkey = cfg.vault_authority(&Address::new_unique()).0;
        assert!(b.exec(&t, i).is_err(), "wrong vault authority");
        // Unregistered trader.
        let stranger = funded(&mut b.svm);
        b.fund(&stranger.pubkey(), BASE, 0);
        assert_eq!(ix_err(b.withdraw(&stranger, BASE, 1)), E::UninitializedAccount);
    }
}

#[test]
fn withdraw_destination_rules() {
    for cfg in CONFIGS {
        let mut b = book(cfg);
        let t = b.trader(1, 1_000, 1_000);
        let tk = t.pubkey();
        let other = b.trader(2, 1, 1);
        // The vault itself (a duplicate account entry), the other vault, the market.
        let mut i = b.withdraw_ix(&tk, BASE, 10);
        i.accounts[2].pubkey = b.vaults[0];
        assert_eq!(ix_err(b.exec(&t, i)), E::InvalidAccountData, "dst = vault");
        let mut i = b.withdraw_ix(&tk, BASE, 10);
        i.accounts[2].pubkey = b.vaults[1];
        assert_eq!(ix_err(b.exec(&t, i)), E::InvalidArgument, "dst = other vault");
        let mut i = b.withdraw_ix(&tk, BASE, 10);
        i.accounts[2].pubkey = b.market;
        assert_eq!(ix_err(b.exec(&t, i)), E::InvalidAccountData, "dst = market (duplicate)");
        // Another trader's token account; a non-token account; the trader's account of the other mint.
        let mut i = b.withdraw_ix(&tk, BASE, 10);
        i.accounts[2].pubkey = b.ata(&other.pubkey(), BASE);
        assert_eq!(ix_err(b.exec(&t, i)), E::IllegalOwner, "someone else's account");
        let mut i = b.withdraw_ix(&tk, BASE, 10);
        i.accounts[2].pubkey = tk;
        i.accounts[2].is_signer = false;
        assert_eq!(ix_err(b.exec(&t, i)), E::InvalidAccountData, "dst = trader wallet");
        let mut i = b.withdraw_ix(&tk, BASE, 10);
        i.accounts[2].pubkey = b.ata(&tk, QUOTE);
        assert!(b.exec(&t, i).is_err(), "dst of the wrong mint");
        // A second token account the trader owns is fine.
        let base_mint = b.mints[0];
        let extra = token_account(&mut b, &base_mint, &tk);
        let mut i = b.withdraw_ix(&tk, BASE, 10);
        i.accounts[2].pubkey = extra;
        ok(b.exec_transfer(&t, i, BASE, -10));
        assert_eq!(token::amount(&b.svm, &extra), 10);
    }
}

#[test]
fn withdraw_debits_free_never_locked() {
    for cfg in CONFIGS {
        let mut b = book(cfg);
        let t = b.trader(1, 100, 10_000);
        ok(b.place(&t, ASK, 50, 100)); // all base locked
        ok(b.place(&t, 0, 10, 600)); // bid locks 6_000 quote
        let m = b.read();
        let tr = m.trader(&t.pubkey());
        assert_eq!((tr.base_free, tr.base_locked, tr.quote_free, tr.quote_locked), (0, 100, 4_000, 6_000));
        assert_eq!(ix_err(b.withdraw(&t, BASE, 1)), E::InsufficientFunds, "base only in locked");
        assert_eq!(ix_err(b.withdraw(&t, QUOTE, 4_001)), E::InsufficientFunds, "more than free");
        assert_eq!(ix_err(b.withdraw(&t, QUOTE, u64::MAX)), E::InsufficientFunds);
        ok(b.withdraw(&t, QUOTE, 4_000));
        let tr = b.read().trader(&t.pubkey()).clone();
        assert_eq!((tr.base_locked, tr.quote_free, tr.quote_locked), (100, 0, 6_000), "locked untouched");
        // Cancelling unlocks; then it is withdrawable.
        ok(b.cancel(&t, 1));
        ok(b.withdraw(&t, BASE, 100));
    }
}

#[test]
fn deposit_withdraw_rejected_while_delegated() {
    for cfg in CONFIGS {
        let mut b = book(cfg);
        let t = b.trader(1, 1_000, 1_000);
        b.fund(&t.pubkey(), BASE, 10);
        let market = b.market;
        let payer = funded(&mut b.svm);
        ok(send(&mut b.svm, &payer, &[cfg.delegate(&payer.pubkey(), &market, None)], &[]));
        assert_eq!(ix_err(b.exec(&t, b.deposit_ix(&t.pubkey(), BASE, 10))), E::IllegalOwner, "base deposit");
        assert_eq!(ix_err(b.exec(&t, b.withdraw_ix(&t.pubkey(), BASE, 10))), E::IllegalOwner, "base withdraw");

        // ER simulation: rejected by the ER's writable-account rule before execution.
        let mut er = b.to_er();
        er.svm.airdrop(&t.pubkey(), LAMPORTS_PER_SOL).unwrap();
        for ix in [er.deposit_ix(&t.pubkey(), BASE, 10), er.withdraw_ix(&t.pubkey(), BASE, 10)] {
            assert_eq!(send_er(&mut er.svm, &t, &[ix], &[market]).unwrap_err().err, TransactionError::InvalidWritableAccount);
        }
        // Trading on the ER is unaffected.
        ok(send_er(&mut er.svm, &t, &[cfg.place(&t.pubkey(), &market, ASK, 5, 5)], &[market]));
        er.check();
    }
}

#[test]
fn donation_does_not_break_withdrawals() {
    for cfg in CONFIGS {
        let mut b = book(cfg);
        let a = b.trader(1, 300, 3_000);
        let c = b.trader(2, 200, 2_000);
        b.donate(BASE, 77);
        b.donate(QUOTE, 5);
        assert_eq!(b.vault_amounts(), (577, 5_005));
        ok(b.place(&a, ASK, 10, 50));
        ok(b.place(&c, 0, 10, 50));
        for kp in [&a, &c] {
            let t = b.read().trader(&kp.pubkey()).clone();
            ok(b.withdraw(kp, BASE, t.base_free));
            ok(b.withdraw(kp, QUOTE, t.quote_free));
        }
        assert_eq!(b.read().totals(), (0, 0));
        assert_eq!(b.vault_amounts(), (77, 5), "only the donation stays");
        // The surplus is nobody's: no trader can withdraw it.
        assert_eq!(ix_err(b.withdraw(&a, BASE, 1)), E::InsufficientFunds);
    }
}

#[test]
fn registration_squatting() {
    for cfg in CONFIGS {
        let mut b = book(cfg);
        // A zero-amount deposit does not register.
        let squatter = funded(&mut b.svm);
        b.fund(&squatter.pubkey(), BASE, 0);
        assert_eq!(ix_err(b.deposit_tokens(&squatter, BASE, 0)), E::InvalidArgument);
        assert_eq!(b.read().num_traders, 0);
        // Fill the table; the next new trader is rejected and existing balances stay put.
        let traders: Vec<Keypair> = (0..cfg.max_traders).map(|i| b.trader(i as u8 + 1, 3, 4)).collect();
        let before = b.read();
        let late = funded(&mut b.svm);
        b.fund(&late.pubkey(), QUOTE, 9);
        assert_eq!(ix_err(b.deposit_tokens(&late, QUOTE, 9)), E::AccountDataTooSmall);
        assert_eq!(b.read(), before);
        assert_eq!(token::amount(&b.svm, &b.ata(&late.pubkey(), QUOTE)), 9, "late trader keeps its tokens");
        // Registered traders withdraw everything; the slots stay theirs.
        ok(b.withdraw(&traders[0], BASE, 3));
        ok(b.withdraw(&traders[0], QUOTE, 4));
        assert_eq!(ix_err(b.deposit_tokens(&late, QUOTE, 9)), E::AccountDataTooSmall);
        assert_eq!(b.read().num_traders as usize, cfg.max_traders);
    }
}
