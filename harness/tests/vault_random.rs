//! Seeded random sequences of deposits, withdrawals, orders, cancels and donations for both
//! configs: on the base layer, then delegated into the ER simulation (trading only; deposit and
//! withdraw must be rejected), then back on the base layer after commit + undelegate. `Book`
//! asserts after every instruction that `vault.amount == Σ(free + locked) + donations` per asset
//! and that a rejected instruction changed nothing; deposit / withdraw outcomes are also checked
//! against the expected result computed from the decoded market.

use magic_svm_test::clob::{Book, Config, ASK, BASE, BID, CONFIGS, QUOTE};
use magic_svm_test::*;
use solana_address::Address;
use solana_instruction::error::InstructionError as E;
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction_error::TransactionError;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        // splitmix64
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn range(&mut self, lo: u64, hi: u64) -> u64 {
        lo + self.below(hi - lo + 1)
    }
}

/// One random instruction. `er` is the delegated market when running on the ER simulation.
fn step(b: &mut Book, rng: &mut Rng, pool: &[Keypair], er: Option<Address>) {
    let t = &pool[rng.below(pool.len() as u64) as usize];
    let tk = t.pubkey();
    let m = b.read();
    let me = m.traders.iter().find(|x| x.owner == tk).cloned();
    let asset = if rng.below(2) == 0 { BASE } else { QUOTE };
    match rng.below(100) {
        0..=24 => {
            let amount = if rng.below(20) == 0 { 0 } else { rng.range(1, 5_000) };
            if let Some(market) = er {
                let ix = b.deposit_ix(&tk, asset, amount);
                assert_eq!(send_er(&mut b.svm, t, &[ix], &[market]).unwrap_err().err, TransactionError::InvalidWritableAccount);
                return;
            }
            b.fund(&tk, asset, amount);
            let res = b.deposit_tokens(t, asset, amount);
            let want = if amount == 0 {
                Err(E::InvalidArgument)
            } else if me.is_none() && m.num_traders as usize == b.cfg.max_traders {
                Err(E::AccountDataTooSmall)
            } else {
                Ok(())
            };
            assert_eq!(res.map(|_| ()).map_err(|f| ix_err(Err(f))), want, "deposit {amount} of asset {asset}");
        }
        25..=44 => {
            let (free, locked) = me.as_ref().map_or((0, 0), |x| {
                if asset == BASE { (x.base_free, x.base_locked) } else { (x.quote_free, x.quote_locked) }
            });
            let amount = match rng.below(4) {
                0 => free,
                1 => 0,
                _ => rng.range(1, free + locked + 3),
            };
            if let Some(market) = er {
                let ix = b.withdraw_ix(&tk, asset, amount);
                assert_eq!(send_er(&mut b.svm, t, &[ix], &[market]).unwrap_err().err, TransactionError::InvalidWritableAccount);
                return;
            }
            let res = b.withdraw(t, asset, amount);
            let want = if amount == 0 {
                Err(E::InvalidArgument)
            } else if me.is_none() {
                Err(E::UninitializedAccount)
            } else if amount > free {
                Err(E::InsufficientFunds)
            } else {
                Ok(())
            };
            assert_eq!(res.map(|_| ()).map_err(|f| ix_err(Err(f))), want, "withdraw {amount} of asset {asset} (free {free}, locked {locked})");
        }
        45..=84 => {
            let side = if rng.below(2) == 0 { BID } else { ASK };
            let _ = b.place(t, side, rng.range(1, 30), rng.range(1, 40));
        }
        85..=94 => {
            let id = match m.orders.iter().find(|o| me.is_some() && m.traders[o.trader_idx as usize].owner == tk) {
                Some(o) if rng.below(4) != 0 => o.order_id,
                _ => rng.range(1, m.next_order_id + 1),
            };
            let _ = b.cancel(t, id);
        }
        _ => {
            if er.is_none() {
                b.donate(asset, rng.range(1, 50));
            }
        }
    }
}

fn run(cfg: Config, seed: u64, steps: usize) {
    let mut rng = Rng(seed);
    let mut b = Book::new(cfg, Keypair::new_from_array([0xA0; 32]));
    let pool: Vec<Keypair> = (0..(cfg.max_traders + 2).min(12))
        .map(|i| {
            let kp = Keypair::new_from_array([0x40 + i as u8; 32]);
            b.svm.airdrop(&kp.pubkey(), 100 * LAMPORTS_PER_SOL).unwrap();
            b.fund(&kp.pubkey(), BASE, 0);
            b.fund(&kp.pubkey(), QUOTE, 0);
            kp
        })
        .collect();
    for _ in 0..steps {
        step(&mut b, &mut rng, &pool, None);
    }

    // Delegate, trade on the ER simulation, commit + undelegate.
    let market = b.market;
    let validator = Validator::new(&mut b.svm);
    let payer = funded(&mut b.svm);
    ok(send(&mut b.svm, &payer, &[cfg.delegate(&payer.pubkey(), &market, Some(validator.pubkey()))], &[]));
    let mut er = b.to_er();
    for kp in &pool {
        er.svm.airdrop(&kp.pubkey(), 100 * LAMPORTS_PER_SOL).unwrap();
    }
    for _ in 0..steps {
        step(&mut er, &mut rng, &pool, Some(market));
    }
    let p = funded(&mut er.svm);
    ok(send(&mut er.svm, &p, &[cfg.commit(&p.pubkey(), &market, true)], &[]));
    let snap = er.svm.get_account(&market).unwrap();
    ok(validator.settle(&mut b.svm, &market, &cfg.program_id, snap.data, snap.lamports, 1, true, &payer.pubkey()));
    assert_eq!(b.expected, er.expected, "ER trading conserves the ledger");
    b.check();

    for _ in 0..steps {
        step(&mut b, &mut rng, &pool, None);
    }

    // Drain: cancel every order, withdraw every balance; only donations remain.
    let m = b.read();
    for o in &m.orders {
        let owner = m.traders[o.trader_idx as usize].owner;
        let kp = pool.iter().find(|k| k.pubkey() == owner).unwrap();
        ok(b.cancel(kp, o.order_id));
    }
    for t in b.read().traders {
        let kp = pool.iter().find(|k| k.pubkey() == t.owner).unwrap();
        for (asset, free) in [(BASE, t.base_free), (QUOTE, t.quote_free)] {
            if free > 0 {
                ok(b.withdraw(kp, asset, free));
            }
        }
    }
    assert_eq!(b.vault_amounts(), b.donated, "{} seed {seed}: only donations left", cfg.name);
}

#[test]
fn random_custody_sequences() {
    for cfg in CONFIGS {
        for seed in 0..4 {
            run(cfg, 0x5EED_0000 + seed, 120);
        }
    }
}
