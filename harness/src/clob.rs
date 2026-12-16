//! `MagicExamples.Clob`: instruction builders, the market decoder and invariant checks, for both
//! example configs. `ts/README.md` documents the same wire format for clients.

use serde_json::{json, Value};

use super::*;

pub const BID: u8 = 0;
pub const ASK: u8 = 1;

/// One compiled CLOB program: its `ClobConfig` and where it is deployed in tests.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    pub name: &'static str,
    pub program_id: Address,
    pub so: &'static str,
    pub tag: [u8; 4],
    pub max_traders: usize,
    pub max_orders: usize,
    pub max_orders_per_trader: usize,
}

pub const DEFAULT: Config = Config {
    name: "default",
    program_id: Address::new_from_array([0xC1; 32]),
    so: "build/clob-default.so",
    tag: *b"clob",
    max_traders: 8,
    max_orders: 16,
    max_orders_per_trader: 6,
};

pub const LARGE: Config = Config {
    name: "large",
    program_id: Address::new_from_array([0xC2; 32]),
    so: "build/clob-large.so",
    tag: *b"clbL",
    max_traders: 64,
    max_orders: 128,
    max_orders_per_trader: 16,
};

pub const CONFIGS: [Config; 2] = [DEFAULT, LARGE];

pub const HEADER_SIZE: usize = 128;
pub const TRADER_STRIDE: usize = 64;
pub const ORDER_STRIDE: usize = 40;

impl Config {
    pub fn order_base(&self) -> usize {
        HEADER_SIZE + TRADER_STRIDE * self.max_traders
    }

    pub fn market_size(&self) -> usize {
        self.order_base() + ORDER_STRIDE * self.max_orders
    }

    /// Market PDA `[tag, authority]`.
    pub fn market(&self, authority: &Address) -> (Address, u8) {
        pda(&[&self.tag, authority.as_ref()], &self.program_id)
    }

    pub fn base_layer(&self) -> LiteSVM {
        base_layer_for(&self.program_id, self.so)
    }

    pub fn er_layer(&self) -> LiteSVM {
        er_layer_for(&self.program_id, self.so)
    }

    fn ix(&self, data: Vec<u8>, accounts: Vec<AccountMeta>) -> Instruction {
        Instruction::new_with_bytes(self.program_id, &data, accounts)
    }

    /// Op 0: `[0, bump]` with the canonical bump.
    pub fn init(&self, payer: &Address) -> Instruction {
        let (market, bump) = self.market(payer);
        self.ix(
            vec![0, bump],
            vec![AccountMeta::new(*payer, true), AccountMeta::new(market, false), AccountMeta::new_readonly(SYSTEM_ID, false)],
        )
    }

    /// Op 1: `[1, base u64, quote u64]`.
    pub fn register_deposit(&self, authority: &Address, market: &Address, trader: &Address, base: u64, quote: u64) -> Instruction {
        let mut data = vec![1];
        data.extend(base.to_le_bytes());
        data.extend(quote.to_le_bytes());
        self.ix(
            data,
            vec![AccountMeta::new_readonly(*authority, true), AccountMeta::new(*market, false), AccountMeta::new_readonly(*trader, false)],
        )
    }

    /// Op 2: `[2, side u8, price u64, qty u64]`.
    pub fn place(&self, trader: &Address, market: &Address, side: u8, price: u64, qty: u64) -> Instruction {
        let mut data = vec![2, side];
        data.extend(price.to_le_bytes());
        data.extend(qty.to_le_bytes());
        self.ix(data, vec![AccountMeta::new_readonly(*trader, true), AccountMeta::new(*market, false)])
    }

    /// Op 3: `[3, order_id u64]`.
    pub fn cancel(&self, trader: &Address, market: &Address, order_id: u64) -> Instruction {
        let mut data = vec![3];
        data.extend(order_id.to_le_bytes());
        self.ix(data, vec![AccountMeta::new_readonly(*trader, true), AccountMeta::new(*market, false)])
    }

    /// Op 4: `[4, has_validator u8, validator 32 bytes?]`.
    pub fn delegate(&self, payer: &Address, market: &Address, validator: Option<Address>) -> Instruction {
        let mut data = vec![4];
        match validator {
            Some(v) => {
                data.push(1);
                data.extend(v.to_bytes());
            }
            None => data.push(0),
        }
        let id = self.program_id;
        self.ix(
            data,
            vec![
                AccountMeta::new(*payer, true),
                AccountMeta::new(*market, false),
                AccountMeta::new_readonly(id, false),
                AccountMeta::new(pda(&[b"buffer", market.as_ref()], &id).0, false),
                AccountMeta::new(dlp_api::pda::delegation_record_pda_from_delegated_account(market), false),
                AccountMeta::new(dlp_api::pda::delegation_metadata_pda_from_delegated_account(market), false),
                AccountMeta::new_readonly(SYSTEM_ID, false),
                AccountMeta::new_readonly(DLP_ID, false),
            ],
        )
    }

    /// Op 5 (commit) or 6 (commit + undelegate).
    pub fn commit(&self, payer: &Address, market: &Address, undelegate: bool) -> Instruction {
        self.ix(
            vec![if undelegate { 6 } else { 5 }],
            vec![
                AccountMeta::new(*payer, true),
                AccountMeta::new(*market, false),
                AccountMeta::new_readonly(MAGIC_ID, false),
                AccountMeta::new(MAGIC_CONTEXT_ID, false),
            ],
        )
    }

    /// Seeds the delegation program stores and passes back to the undelegate callback.
    pub fn seeds(&self, authority: &Address) -> Vec<Vec<u8>> {
        vec![self.tag.to_vec(), authority.to_bytes().to_vec()]
    }

    pub fn decode(&self, data: &[u8]) -> Market {
        assert_eq!(data.len(), self.market_size(), "market size for config {}", self.name);
        let u64_at = |o: usize| u64::from_le_bytes(data[o..o + 8].try_into().unwrap());
        let key_at = |o: usize| Address::try_from(&data[o..o + 32]).unwrap();
        let num_traders = u64_at(48);
        let traders = (0..(num_traders as usize).min(self.max_traders))
            .map(|i| {
                let o = HEADER_SIZE + TRADER_STRIDE * i;
                Trader {
                    owner: key_at(o),
                    base_free: u64_at(o + 32),
                    base_locked: u64_at(o + 40),
                    quote_free: u64_at(o + 48),
                    quote_locked: u64_at(o + 56),
                }
            })
            .collect();
        let orders = (0..self.max_orders)
            .map(|slot| (slot, self.order_base() + ORDER_STRIDE * slot))
            .filter(|&(_, o)| data[o] == 1)
            .map(|(slot, o)| Order {
                slot,
                side: data[o + 1],
                trader_idx: data[o + 2],
                order_id: u64_at(o + 8),
                price: u64_at(o + 16),
                remaining: u64_at(o + 24),
                orig_qty: u64_at(o + 32),
            })
            .collect();
        Market {
            initialized: data[0] == 1,
            bump: data[1],
            authority: key_at(8),
            next_order_id: u64_at(40),
            num_traders,
            total_trades: u64_at(56),
            total_base_vol: u64_at(64),
            total_quote_vol: u64_at(72),
            last_price: u64_at(80),
            last_qty: u64_at(88),
            last_side: data[96],
            seq: u64_at(104),
            traders,
            orders,
        }
    }

    pub fn read(&self, svm: &LiteSVM, market: &Address) -> Market {
        self.decode(&svm.get_account(market).expect("market account").data)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trader {
    pub owner: Address,
    pub base_free: u64,
    pub base_locked: u64,
    pub quote_free: u64,
    pub quote_locked: u64,
}

/// An active (`active == 1`) order slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Order {
    pub slot: usize,
    pub side: u8,
    pub trader_idx: u8,
    pub order_id: u64,
    pub price: u64,
    pub remaining: u64,
    pub orig_qty: u64,
}

/// Decoded market: the first `min(num_traders, max_traders)` trader records and every active
/// order in slot order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Market {
    pub initialized: bool,
    pub bump: u8,
    pub authority: Address,
    pub next_order_id: u64,
    pub num_traders: u64,
    pub total_trades: u64,
    pub total_base_vol: u64,
    pub total_quote_vol: u64,
    pub last_price: u64,
    pub last_qty: u64,
    pub last_side: u8,
    pub seq: u64,
    pub traders: Vec<Trader>,
    pub orders: Vec<Order>,
}

impl Market {
    pub fn trader(&self, owner: &Address) -> &Trader {
        self.traders.iter().find(|t| t.owner == *owner).expect("registered trader")
    }

    /// Σ(free + locked) over traders, per asset: `(base, quote)`.
    pub fn totals(&self) -> (u128, u128) {
        self.traders.iter().fold((0, 0), |(b, q), t| {
            (b + t.base_free as u128 + t.base_locked as u128, q + t.quote_free as u128 + t.quote_locked as u128)
        })
    }

    pub fn best_bid(&self) -> Option<u64> {
        self.orders.iter().filter(|o| o.side == BID).map(|o| o.price).max()
    }

    pub fn best_ask(&self) -> Option<u64> {
        self.orders.iter().filter(|o| o.side == ASK).map(|o| o.price).min()
    }

    /// Structural invariants after any successful instruction: caps hold, the book is not
    /// crossed, and every trader's locked balances equal the collateral of their resting orders.
    pub fn check_invariants(&self, cfg: &Config) {
        assert!(self.num_traders as usize <= cfg.max_traders, "numTraders over cap");
        assert!(self.orders.len() <= cfg.max_orders);
        if let (Some(bid), Some(ask)) = (self.best_bid(), self.best_ask()) {
            assert!(bid < ask, "book crossed: bid {bid} >= ask {ask}");
        }
        for (i, t) in self.traders.iter().enumerate() {
            let mine: Vec<&Order> = self.orders.iter().filter(|o| o.trader_idx as usize == i).collect();
            assert!(mine.len() <= cfg.max_orders_per_trader, "trader {i} over per-trader cap");
            let base: u64 = mine.iter().filter(|o| o.side == ASK).map(|o| o.remaining).sum();
            let quote: u64 = mine.iter().filter(|o| o.side == BID).map(|o| o.remaining * o.price).sum();
            assert_eq!(t.base_locked, base, "trader {i} base_locked vs resting asks");
            assert_eq!(t.quote_locked, quote, "trader {i} quote_locked vs resting bids");
        }
        for o in &self.orders {
            assert!((o.trader_idx as u64) < self.num_traders && o.remaining > 0 && o.remaining <= o.orig_qty);
            assert!(o.order_id < self.next_order_id);
        }
    }

    /// The decoded-JSON contract shared with the TS decoder (`ts/README.md`): `u64` as decimal
    /// strings, `u8` as numbers, keys as base58.
    pub fn to_json(&self) -> Value {
        json!({
            "initialized": self.initialized,
            "bump": self.bump,
            "authority": self.authority.to_string(),
            "nextOrderId": self.next_order_id.to_string(),
            "numTraders": self.num_traders.to_string(),
            "totalTrades": self.total_trades.to_string(),
            "totalBaseVol": self.total_base_vol.to_string(),
            "totalQuoteVol": self.total_quote_vol.to_string(),
            "lastPrice": self.last_price.to_string(),
            "lastQty": self.last_qty.to_string(),
            "lastSide": self.last_side,
            "seq": self.seq.to_string(),
            "traders": self.traders.iter().map(|t| json!({
                "owner": t.owner.to_string(),
                "baseFree": t.base_free.to_string(),
                "baseLocked": t.base_locked.to_string(),
                "quoteFree": t.quote_free.to_string(),
                "quoteLocked": t.quote_locked.to_string(),
            })).collect::<Vec<_>>(),
            "orders": self.orders.iter().map(|o| json!({
                "slot": o.slot,
                "side": o.side,
                "traderIdx": o.trader_idx,
                "orderId": o.order_id.to_string(),
                "price": o.price.to_string(),
                "remaining": o.remaining.to_string(),
                "origQty": o.orig_qty.to_string(),
            })).collect::<Vec<_>>(),
        })
    }
}

/// A market under test on one SVM: sends instructions and checks the invariants and per-asset
/// conservation after every successful one.
pub struct Book {
    pub cfg: Config,
    pub svm: LiteSVM,
    pub authority: Keypair,
    pub market: Address,
    /// Expected Σ(free + locked) per asset: changes only through register/deposit.
    pub expected: (u128, u128),
}

impl Book {
    /// Base layer with an initialized market owned by `authority`.
    pub fn new(cfg: Config, authority: Keypair) -> Self {
        let mut svm = cfg.base_layer();
        svm.airdrop(&authority.pubkey(), 100 * LAMPORTS_PER_SOL).unwrap();
        let market = cfg.market(&authority.pubkey()).0;
        ok(send(&mut svm, &authority, &[cfg.init(&authority.pubkey())], &[]));
        let book = Book { cfg, svm, authority, market, expected: (0, 0) };
        book.check();
        book
    }

    pub fn read(&self) -> Market {
        self.cfg.read(&self.svm, &self.market)
    }

    pub fn check(&self) {
        let m = self.read();
        m.check_invariants(&self.cfg);
        assert_eq!(m.totals(), self.expected, "per-asset conservation");
    }

    /// A funded trader with a deterministic key, registered with `base` / `quote`.
    pub fn trader(&mut self, seed: u8, base: u64, quote: u64) -> Keypair {
        let kp = Keypair::new_from_array([seed; 32]);
        self.svm.airdrop(&kp.pubkey(), 10 * LAMPORTS_PER_SOL).unwrap();
        self.deposit(&kp.pubkey(), base, quote);
        kp
    }

    pub fn deposit(&mut self, trader: &Address, base: u64, quote: u64) {
        let ix = self.cfg.register_deposit(&self.authority.pubkey(), &self.market, trader, base, quote);
        ok(send(&mut self.svm, &self.authority, &[ix], &[]));
        self.expected.0 += base as u128;
        self.expected.1 += quote as u128;
        self.check();
    }

    /// Send `ix` signed by `signer`; on success check invariants + conservation, on failure
    /// check the market is unchanged.
    pub fn exec(&mut self, signer: &Keypair, ix: Instruction) -> TxResult {
        let before = self.svm.get_account(&self.market).map(|a| a.data);
        let res = send(&mut self.svm, signer, &[ix], &[]);
        if res.is_ok() {
            self.check();
        } else {
            assert_eq!(self.svm.get_account(&self.market).map(|a| a.data), before, "failed tx changed the market");
        }
        res
    }

    pub fn place(&mut self, trader: &Keypair, side: u8, price: u64, qty: u64) -> TxResult {
        let ix = self.cfg.place(&trader.pubkey(), &self.market, side, price, qty);
        self.exec(trader, ix)
    }

    pub fn cancel(&mut self, trader: &Keypair, order_id: u64) -> TxResult {
        let ix = self.cfg.cancel(&trader.pubkey(), &self.market, order_id);
        self.exec(trader, ix)
    }
}
