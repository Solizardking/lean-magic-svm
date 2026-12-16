//! Blind adversarial suite for phase-02 (MagicCLOB on MagicSVM).
//!
//! Written only from the public contract (`ts/README.md`, `vectors/clob_layout_*.json`), the
//! phase-02 plan (invariants + adversarial cases, access rules) and the original
//! `lean-clob-er` `Market.lean` semantics. No implementation code was read.
//!
//! - Seeded, std-only randomized stateful tests drive both compiled binaries
//!   (`build/clob-default.so`, `build/clob-large.so`) on the base layer (real delegation program),
//!   through delegation into the ER simulation, and back after commit + undelegate. After every
//!   step the market account is decoded from the layout JSON and compared to a pure Rust
//!   reference model; rejected transactions must leave the bytes untouched; global invariants
//!   are checked on the decoded on-chain state independently of the model.
//! - Targeted hostile tests cover every adversarial case listed in the phase file.

#![allow(deprecated)]

use std::collections::{BTreeMap, HashMap};

use litesvm::LiteSVM;
use magic_svm_test::*;
use serde_json::Value;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::error::InstructionError as E;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction_error::TransactionError;

// =============================================================================================
// RNG (std only, deterministic)
// =============================================================================================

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
    fn chance(&mut self, pct: u64) -> bool {
        self.below(100) < pct
    }
    fn secret(&mut self) -> [u8; 32] {
        let mut s = [0u8; 32];
        for c in s.chunks_mut(8) {
            c.copy_from_slice(&self.next().to_le_bytes());
        }
        s
    }
}

// =============================================================================================
// Layout JSON (the public contract) and decoder
// =============================================================================================

type Fields = HashMap<String, (usize, String)>;

#[derive(Clone)]
struct Rec {
    base: usize,
    stride: usize,
    count: usize,
    fields: Fields,
}

#[derive(Clone)]
struct Layout {
    max_traders: usize,
    max_orders: usize,
    per_trader: usize,
    tag: [u8; 4],
    market_size: usize,
    header: Fields,
    trader: Rec,
    order: Rec,
}

fn parse_fields(v: &Value) -> Fields {
    v.as_array()
        .expect("fields array")
        .iter()
        .map(|f| {
            (
                f["name"].as_str().unwrap().to_string(),
                (f["offset"].as_u64().unwrap() as usize, f["type"].as_str().unwrap().to_string()),
            )
        })
        .collect()
}

fn parse_rec(v: &Value) -> Rec {
    Rec {
        base: v["base"].as_u64().unwrap() as usize,
        stride: v["stride"].as_u64().unwrap() as usize,
        count: v["count"].as_u64().unwrap() as usize,
        fields: parse_fields(&v["fields"]),
    }
}

fn load_layout(rel: &str) -> Layout {
    let v: Value = serde_json::from_slice(&std::fs::read(repo_path(rel)).unwrap()).unwrap();
    assert_eq!(v["schema"], "magic-clob-layout/v1");
    let tag_hex = v["tag"].as_str().unwrap();
    let mut tag = [0u8; 4];
    for (i, t) in tag.iter_mut().enumerate() {
        *t = u8::from_str_radix(&tag_hex[2 * i..2 * i + 2], 16).unwrap();
    }
    assert_eq!(v["seeds"], serde_json::json!(["tag", "authority"]));
    let l = Layout {
        max_traders: v["maxTraders"].as_u64().unwrap() as usize,
        max_orders: v["maxOrders"].as_u64().unwrap() as usize,
        per_trader: v["maxOrdersPerTrader"].as_u64().unwrap() as usize,
        tag,
        market_size: v["marketSize"].as_u64().unwrap() as usize,
        header: parse_fields(&v["header"]["fields"]),
        trader: parse_rec(&v["trader"]),
        order: parse_rec(&v["order"]),
    };
    assert_eq!(l.trader.count, l.max_traders);
    assert_eq!(l.order.count, l.max_orders);
    assert_eq!(l.market_size, l.order.base + l.order.count * l.order.stride, "marketSize formula");
    l
}

fn rd64(d: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(d[off..off + 8].try_into().unwrap())
}
fn rdpk(d: &[u8], off: usize) -> Address {
    Address::new_from_array(d[off..off + 32].try_into().unwrap())
}

impl Layout {
    fn off(f: &Fields, name: &str, ty: &str) -> usize {
        let (o, t) = f.get(name).unwrap_or_else(|| panic!("layout field {name} missing"));
        assert_eq!(t, ty, "type of {name}");
        *o
    }
    fn hdr(&self, name: &str, ty: &str) -> usize {
        Self::off(&self.header, name, ty)
    }
    fn tr(&self, i: usize, name: &str, ty: &str) -> usize {
        self.trader.base + i * self.trader.stride + Self::off(&self.trader.fields, name, ty)
    }
    fn ord(&self, j: usize, name: &str, ty: &str) -> usize {
        self.order.base + j * self.order.stride + Self::off(&self.order.fields, name, ty)
    }

    fn decode(&self, d: &[u8]) -> Market {
        assert_eq!(d.len(), self.market_size, "market data length");
        let h64 = |n: &str| rd64(d, self.hdr(n, "u64"));
        let h8 = |n: &str| d[self.hdr(n, "u8")];
        let num_traders = h64("numTraders");
        let shown = (num_traders as usize).min(self.max_traders);
        let traders = (0..shown)
            .map(|i| Trader {
                owner: rdpk(d, self.tr(i, "owner", "pubkey")),
                base_free: rd64(d, self.tr(i, "baseFree", "u64")),
                base_locked: rd64(d, self.tr(i, "baseLocked", "u64")),
                quote_free: rd64(d, self.tr(i, "quoteFree", "u64")),
                quote_locked: rd64(d, self.tr(i, "quoteLocked", "u64")),
            })
            .collect();
        let mut orders = Vec::new();
        for j in 0..self.max_orders {
            let active = d[self.ord(j, "active", "u8")];
            assert!(active <= 1, "order slot {j} active byte = {active}");
            if active == 1 {
                orders.push(Order {
                    slot: j,
                    side: d[self.ord(j, "side", "u8")],
                    trader_idx: d[self.ord(j, "traderIdx", "u8")],
                    order_id: rd64(d, self.ord(j, "orderId", "u64")),
                    price: rd64(d, self.ord(j, "price", "u64")),
                    remaining: rd64(d, self.ord(j, "remaining", "u64")),
                    orig_qty: rd64(d, self.ord(j, "origQty", "u64")),
                });
            }
        }
        Market {
            initialized: h8("initialized"),
            bump: h8("bump"),
            authority: rdpk(d, self.hdr("authority", "pubkey")),
            next_order_id: h64("nextOrderId"),
            num_traders,
            total_trades: h64("totalTrades"),
            total_base_vol: h64("totalBaseVol"),
            total_quote_vol: h64("totalQuoteVol"),
            last_price: h64("lastPrice"),
            last_qty: h64("lastQty"),
            last_side: h8("lastSide"),
            seq: h64("seq"),
            traders,
            orders,
        }
    }

    /// Bytes of an initialized, empty market in this layout (used to forge cross-config accounts).
    fn forge(&self, authority: &Address, bump: u8, traders: &[(Address, u64, u64)]) -> Vec<u8> {
        let mut d = vec![0u8; self.market_size];
        d[self.hdr("initialized", "u8")] = 1;
        d[self.hdr("bump", "u8")] = bump;
        let a = self.hdr("authority", "pubkey");
        d[a..a + 32].copy_from_slice(authority.as_ref());
        let n = self.hdr("nextOrderId", "u64");
        d[n..n + 8].copy_from_slice(&1u64.to_le_bytes());
        let n = self.hdr("numTraders", "u64");
        d[n..n + 8].copy_from_slice(&(traders.len() as u64).to_le_bytes());
        for (i, (k, b, q)) in traders.iter().enumerate() {
            let o = self.tr(i, "owner", "pubkey");
            d[o..o + 32].copy_from_slice(k.as_ref());
            let o = self.tr(i, "baseFree", "u64");
            d[o..o + 8].copy_from_slice(&b.to_le_bytes());
            let o = self.tr(i, "quoteFree", "u64");
            d[o..o + 8].copy_from_slice(&q.to_le_bytes());
        }
        d
    }
}

// =============================================================================================
// Configs
// =============================================================================================

struct Cfg {
    name: &'static str,
    so: &'static str,
    pid: Address,
    l: Layout,
}

fn cfg_default() -> Cfg {
    let l = load_layout("vectors/clob_layout_default.json");
    assert_eq!((l.max_traders, l.max_orders, l.per_trader, l.market_size), (8, 16, 6, 1280));
    assert_eq!(&l.tag, b"clob");
    Cfg { name: "default", so: "build/clob-default.so", pid: Address::new_from_array([0xC1; 32]), l }
}

fn cfg_large() -> Cfg {
    let l = load_layout("vectors/clob_layout_large.json");
    assert_eq!((l.max_traders, l.max_orders, l.per_trader, l.market_size), (64, 128, 16, 9344));
    assert_eq!(&l.tag, b"clbL");
    Cfg { name: "large", so: "build/clob-large.so", pid: Address::new_from_array([0xC2; 32]), l }
}

fn market_pda(c: &Cfg, authority: &Address) -> (Address, u8) {
    pda(&[&c.l.tag[..], authority.as_ref()], &c.pid)
}

// =============================================================================================
// Instruction builders (from the README table)
// =============================================================================================

fn meta_signer(k: &Address, signs: bool, writable: bool) -> AccountMeta {
    if writable {
        AccountMeta::new(*k, signs)
    } else {
        AccountMeta::new_readonly(*k, signs)
    }
}

fn ix_init(c: &Cfg, payer: &Address, market: &Address, bump: u8) -> Instruction {
    Instruction::new_with_bytes(
        c.pid,
        &[0, bump],
        vec![AccountMeta::new(*payer, true), AccountMeta::new(*market, false), AccountMeta::new_readonly(SYSTEM_ID, false)],
    )
}

fn data_register(base: u64, quote: u64) -> Vec<u8> {
    let mut d = vec![1];
    d.extend(base.to_le_bytes());
    d.extend(quote.to_le_bytes());
    d
}

fn ix_register(c: &Cfg, auth: &Address, auth_signs: bool, market: &Address, trader: &Address, base: u64, quote: u64) -> Instruction {
    Instruction::new_with_bytes(
        c.pid,
        &data_register(base, quote),
        vec![meta_signer(auth, auth_signs, false), AccountMeta::new(*market, false), AccountMeta::new_readonly(*trader, false)],
    )
}

fn data_place(side: u8, price: u64, qty: u64) -> Vec<u8> {
    let mut d = vec![2, side];
    d.extend(price.to_le_bytes());
    d.extend(qty.to_le_bytes());
    d
}

fn ix_place(c: &Cfg, trader: &Address, signs: bool, market: &Address, side: u8, price: u64, qty: u64) -> Instruction {
    Instruction::new_with_bytes(
        c.pid,
        &data_place(side, price, qty),
        vec![meta_signer(trader, signs, false), AccountMeta::new(*market, false)],
    )
}

fn data_cancel(id: u64) -> Vec<u8> {
    let mut d = vec![3];
    d.extend(id.to_le_bytes());
    d
}

fn ix_cancel(c: &Cfg, trader: &Address, signs: bool, market: &Address, id: u64) -> Instruction {
    Instruction::new_with_bytes(c.pid, &data_cancel(id), vec![meta_signer(trader, signs, false), AccountMeta::new(*market, false)])
}

fn buffer_of(c: &Cfg, market: &Address) -> Address {
    pda(&[b"buffer", market.as_ref()], &c.pid).0
}

fn ix_delegate(c: &Cfg, payer: &Address, signs: bool, market: &Address, validator: Option<Address>) -> Instruction {
    let mut data = vec![4];
    match validator {
        Some(v) => {
            data.push(1);
            data.extend(v.to_bytes());
        }
        None => data.push(0),
    }
    Instruction::new_with_bytes(
        c.pid,
        &data,
        vec![
            AccountMeta::new(*payer, signs),
            AccountMeta::new(*market, false),
            AccountMeta::new_readonly(c.pid, false),
            AccountMeta::new(buffer_of(c, market), false),
            AccountMeta::new(dlp_api::pda::delegation_record_pda_from_delegated_account(market), false),
            AccountMeta::new(dlp_api::pda::delegation_metadata_pda_from_delegated_account(market), false),
            AccountMeta::new_readonly(SYSTEM_ID, false),
            AccountMeta::new_readonly(DLP_ID, false),
        ],
    )
}

fn ix_commit(c: &Cfg, payer: &Address, signs: bool, market: &Address, undelegate: bool) -> Instruction {
    Instruction::new_with_bytes(
        c.pid,
        &[if undelegate { 6 } else { 5 }],
        vec![
            AccountMeta::new(*payer, signs),
            AccountMeta::new(*market, false),
            AccountMeta::new_readonly(MAGIC_ID, false),
            AccountMeta::new(MAGIC_CONTEXT_ID, false),
        ],
    )
}

fn ix_cu_limit(units: u32) -> Instruction {
    let mut data = vec![2u8];
    data.extend(units.to_le_bytes());
    Instruction::new_with_bytes(Address::from_str_const("ComputeBudget111111111111111111111111111111"), &data, vec![])
}

/// Send and return `(Ok(cu) | Err(InstructionError), logs)`. Panics on non-instruction errors.
fn exec(svm: &mut LiteSVM, payer: &Keypair, ixs: &[Instruction], fake: &[Address]) -> (Result<u64, E>, Vec<String>) {
    match send(svm, payer, ixs, fake) {
        Ok(m) => (Ok(m.compute_units_consumed), m.logs),
        Err(f) => match f.err {
            TransactionError::InstructionError(_, e) => (Err(e), f.meta.logs),
            other => panic!("non-instruction tx error {other:?}\n{}", f.meta.logs.join("\n")),
        },
    }
}

// =============================================================================================
// Reference model (pure Rust, mirrors lean-clob-er Market.lean semantics)
// =============================================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
struct Trader {
    owner: Address,
    base_free: u64,
    base_locked: u64,
    quote_free: u64,
    quote_locked: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Order {
    slot: usize,
    side: u8,
    trader_idx: u8,
    order_id: u64,
    price: u64,
    remaining: u64,
    orig_qty: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Market {
    initialized: u8,
    bump: u8,
    authority: Address,
    next_order_id: u64,
    num_traders: u64,
    total_trades: u64,
    total_base_vol: u64,
    total_quote_vol: u64,
    last_price: u64,
    last_qty: u64,
    last_side: u8,
    seq: u64,
    traders: Vec<Trader>,
    /// Active orders in slot order.
    orders: Vec<Order>,
}

#[derive(Default, Clone, Copy, Debug)]
struct PlaceInfo {
    fills: u64,
    stp: u64,
    rested: bool,
    refunded: bool,
}

fn add(a: u64, b: u64) -> Result<u64, E> {
    a.checked_add(b).ok_or(E::ArithmeticOverflow)
}
fn sub(a: u64, b: u64, e: E) -> Result<u64, E> {
    a.checked_sub(b).ok_or(e)
}
fn mul(a: u64, b: u64) -> Result<u64, E> {
    a.checked_mul(b).ok_or(E::ArithmeticOverflow)
}

impl Market {
    fn find_trader(&self, k: &Address) -> Option<usize> {
        self.traders.iter().position(|t| t.owner == *k)
    }

    fn register(&mut self, l: &Layout, signer: &Address, trader: &Address, base: u64, quote: u64) -> Result<(), E> {
        if *signer != self.authority {
            return Err(E::MissingRequiredSignature);
        }
        let idx = match self.find_trader(trader) {
            Some(i) => i,
            None => {
                if self.traders.len() >= l.max_traders {
                    return Err(E::AccountDataTooSmall);
                }
                self.traders.push(Trader { owner: *trader, base_free: 0, base_locked: 0, quote_free: 0, quote_locked: 0 });
                self.num_traders += 1;
                self.traders.len() - 1
            }
        };
        let t = &mut self.traders[idx];
        t.base_free = add(t.base_free, base)?;
        t.quote_free = add(t.quote_free, quote)?;
        self.seq = add(self.seq, 1)?;
        Ok(())
    }

    fn best_match(&self, side: u8, price: u64) -> Option<usize> {
        let mut best: Option<usize> = None;
        for (i, o) in self.orders.iter().enumerate() {
            if o.side == side {
                continue;
            }
            let crosses = if side == 0 { o.price <= price } else { o.price >= price };
            if !crosses {
                continue;
            }
            best = Some(match best {
                None => i,
                Some(b) => {
                    let bo = &self.orders[b];
                    let better = if side == 0 {
                        o.price < bo.price || (o.price == bo.price && o.order_id < bo.order_id)
                    } else {
                        o.price > bo.price || (o.price == bo.price && o.order_id < bo.order_id)
                    };
                    if better { i } else { b }
                }
            });
        }
        best
    }

    /// Remove order `i` and unlock its remaining collateral to its owner.
    fn unlock(&mut self, i: usize) -> Result<(), E> {
        let o = self.orders.remove(i);
        let t = &mut self.traders[o.trader_idx as usize];
        if o.side == 0 {
            let r = mul(o.remaining, o.price)?;
            t.quote_locked = sub(t.quote_locked, r, E::ArithmeticOverflow)?;
            t.quote_free = add(t.quote_free, r)?;
        } else {
            t.base_locked = sub(t.base_locked, o.remaining, E::ArithmeticOverflow)?;
            t.base_free = add(t.base_free, o.remaining)?;
        }
        Ok(())
    }

    fn settle(&mut self, side: u8, ti: usize, mi: usize, taker_price: u64, maker_price: u64, fill: u64) -> Result<(), E> {
        let exec = mul(fill, maker_price)?;
        if side == 0 {
            let cost = mul(fill, taker_price)?;
            let improvement = sub(cost, exec, E::ArithmeticOverflow)?;
            let t = &mut self.traders[ti];
            t.quote_locked = sub(t.quote_locked, cost, E::InsufficientFunds)?;
            t.quote_free = add(t.quote_free, improvement)?;
            t.base_free = add(t.base_free, fill)?;
            let m = &mut self.traders[mi];
            m.base_locked = sub(m.base_locked, fill, E::InsufficientFunds)?;
            m.quote_free = add(m.quote_free, exec)?;
        } else {
            let t = &mut self.traders[ti];
            t.base_locked = sub(t.base_locked, fill, E::InsufficientFunds)?;
            t.quote_free = add(t.quote_free, exec)?;
            let m = &mut self.traders[mi];
            m.quote_locked = sub(m.quote_locked, exec, E::InsufficientFunds)?;
            m.base_free = add(m.base_free, fill)?;
        }
        self.total_trades = add(self.total_trades, 1)?;
        self.total_base_vol = add(self.total_base_vol, fill)?;
        self.total_quote_vol = add(self.total_quote_vol, exec)?;
        self.last_price = maker_price;
        self.last_qty = fill;
        self.last_side = side;
        Ok(())
    }

    fn place(&mut self, l: &Layout, signer: &Address, side: u8, price: u64, qty: u64) -> Result<PlaceInfo, E> {
        let mut info = PlaceInfo::default();
        if side > 1 || price == 0 || qty == 0 {
            return Err(E::InvalidArgument);
        }
        let notional = mul(price, qty)?;
        let ti = self.find_trader(signer).ok_or(E::UninitializedAccount)?;
        {
            let t = &mut self.traders[ti];
            if side == 0 {
                t.quote_free = sub(t.quote_free, notional, E::InsufficientFunds)?;
                t.quote_locked = add(t.quote_locked, notional)?;
            } else {
                t.base_free = sub(t.base_free, qty, E::InsufficientFunds)?;
                t.base_locked = add(t.base_locked, qty)?;
            }
        }
        let mut rem = qty;
        let mut fuel = l.max_orders;
        while rem > 0 && fuel > 0 {
            let Some(b) = self.best_match(side, price) else { break };
            let mk = self.orders[b].clone();
            if mk.trader_idx as usize == ti {
                self.unlock(b)?;
                info.stp += 1;
            } else {
                let fill = rem.min(mk.remaining);
                self.settle(side, ti, mk.trader_idx as usize, price, mk.price, fill)?;
                info.fills += 1;
                self.orders[b].remaining -= fill;
                if self.orders[b].remaining == 0 {
                    self.orders.remove(b);
                }
                rem -= fill;
            }
            fuel -= 1;
        }
        if rem > 0 {
            let free_slot = (0..l.max_orders).find(|s| !self.orders.iter().any(|o| o.slot == *s));
            let mine = self.orders.iter().filter(|o| o.trader_idx as usize == ti).count();
            match free_slot {
                Some(slot) if mine < l.per_trader => {
                    let oid = self.next_order_id;
                    self.next_order_id = add(oid, 1)?;
                    let o = Order { slot, side, trader_idx: ti as u8, order_id: oid, price, remaining: rem, orig_qty: qty };
                    let pos = self.orders.iter().position(|x| x.slot > slot).unwrap_or(self.orders.len());
                    self.orders.insert(pos, o);
                    info.rested = true;
                }
                _ => {
                    if rem == qty {
                        return Err(E::AccountDataTooSmall);
                    }
                    let t = &mut self.traders[ti];
                    if side == 0 {
                        let r = mul(rem, price)?;
                        t.quote_locked = sub(t.quote_locked, r, E::ArithmeticOverflow)?;
                        t.quote_free = add(t.quote_free, r)?;
                    } else {
                        t.base_locked = sub(t.base_locked, rem, E::ArithmeticOverflow)?;
                        t.base_free = add(t.base_free, rem)?;
                    }
                    info.refunded = true;
                }
            }
        }
        self.seq = add(self.seq, 1)?;
        Ok(info)
    }

    fn cancel(&mut self, signer: &Address, id: u64) -> Result<(), E> {
        let ti = self.find_trader(signer).ok_or(E::UninitializedAccount)?;
        let pos = self.orders.iter().position(|o| o.order_id == id).ok_or(E::InvalidArgument)?;
        if self.orders[pos].trader_idx as usize != ti {
            return Err(E::MissingRequiredSignature);
        }
        self.unlock(pos)?;
        self.seq = add(self.seq, 1)?;
        Ok(())
    }

    fn sums(&self) -> (u128, u128) {
        let b = self.traders.iter().map(|t| t.base_free as u128 + t.base_locked as u128).sum();
        let q = self.traders.iter().map(|t| t.quote_free as u128 + t.quote_locked as u128).sum();
        (b, q)
    }
}

fn diff(a: &Market, b: &Market) -> String {
    let mut out = String::new();
    macro_rules! f {
        ($($n:ident),*) => {$(
            if a.$n != b.$n { out += &format!("  {}: chain={:?} model={:?}\n", stringify!($n), a.$n, b.$n); }
        )*};
    }
    f!(initialized, bump, authority, next_order_id, num_traders, total_trades, total_base_vol, total_quote_vol, last_price, last_qty, last_side, seq);
    for i in 0..a.traders.len().max(b.traders.len()) {
        if a.traders.get(i) != b.traders.get(i) {
            out += &format!("  trader[{i}]: chain={:?}\n             model={:?}\n", a.traders.get(i), b.traders.get(i));
        }
    }
    if a.orders != b.orders {
        out += &format!("  orders chain={:#?}\n  orders model={:#?}\n", a.orders, b.orders);
    }
    out
}

/// Invariants checked on the decoded on-chain state, independent of the model.
fn check_invariants(l: &Layout, m: &Market, deposited: (u128, u128), ctx: &str) {
    assert_eq!(m.initialized, 1, "{ctx}: initialized");
    assert!(m.num_traders as usize <= l.max_traders, "{ctx}: numTraders {} > max", m.num_traders);
    assert!(m.orders.len() <= l.max_orders, "{ctx}: too many orders");
    let mut per: BTreeMap<u8, usize> = BTreeMap::new();
    let mut ids = std::collections::BTreeSet::new();
    let mut qlock = vec![0u128; m.traders.len()];
    let mut block = vec![0u128; m.traders.len()];
    for o in &m.orders {
        assert!(o.side <= 1, "{ctx}: order side {}", o.side);
        assert!((o.trader_idx as u64) < m.num_traders, "{ctx}: order trader idx {} >= numTraders", o.trader_idx);
        assert!(o.remaining > 0 && o.remaining <= o.orig_qty, "{ctx}: remaining {} origQty {}", o.remaining, o.orig_qty);
        assert!(o.price > 0, "{ctx}: zero price resting");
        assert!(o.order_id >= 1 && o.order_id < m.next_order_id, "{ctx}: order id {} vs next {}", o.order_id, m.next_order_id);
        assert!(ids.insert(o.order_id), "{ctx}: duplicate order id {}", o.order_id);
        *per.entry(o.trader_idx).or_default() += 1;
        if o.side == 0 {
            qlock[o.trader_idx as usize] += o.remaining as u128 * o.price as u128;
        } else {
            block[o.trader_idx as usize] += o.remaining as u128;
        }
    }
    for (t, n) in &per {
        assert!(*n <= l.per_trader, "{ctx}: trader {t} has {n} > {} orders", l.per_trader);
    }
    for (i, t) in m.traders.iter().enumerate() {
        assert_eq!(t.quote_locked as u128, qlock[i], "{ctx}: trader {i} quoteLocked != sum(bid rem*price)");
        assert_eq!(t.base_locked as u128, block[i], "{ctx}: trader {i} baseLocked != sum(ask rem)");
    }
    let best_bid = m.orders.iter().filter(|o| o.side == 0).map(|o| o.price).max();
    let best_ask = m.orders.iter().filter(|o| o.side == 1).map(|o| o.price).min();
    if let (Some(b), Some(a)) = (best_bid, best_ask) {
        assert!(b < a, "{ctx}: crossed book bid {b} >= ask {a}");
    }
    assert_eq!(m.sums(), deposited, "{ctx}: per-asset sum(free+locked) != total deposited");
}

// =============================================================================================
// World: one market on base / ER, with model and checks after every step
// =============================================================================================

#[derive(Default, Debug)]
struct Stats {
    ok: BTreeMap<&'static str, u64>,
    rejected: BTreeMap<String, u64>,
    fills: u64,
    stp: u64,
    rested: u64,
    refunds: u64,
    commits: u64,
    settles: u64,
    max_cu: u64,
}

struct World<'c> {
    c: &'c Cfg,
    seed: u64,
    base: LiteSVM,
    er: Option<LiteSVM>,
    validator: Validator,
    market: Address,
    model: Market,
    /// Pool of trader secrets; index 0 is the market authority.
    pool: Vec<[u8; 32]>,
    outsider: [u8; 32],
    deposited: (u128, u128),
    step: usize,
    trace: Vec<String>,
    stats: Stats,
    nonce: u64,
    delegator: Option<[u8; 32]>,
    cu_limit: Option<u32>,
}

fn kp(s: &[u8; 32]) -> Keypair {
    Keypair::new_from_array(*s)
}

impl<'c> World<'c> {
    fn new(c: &'c Cfg, seed: u64, pool_size: usize) -> Self {
        let mut base = base_layer_for(&c.pid, c.so);
        let validator = Validator::new(&mut base);
        let mut r = Rng(seed ^ 0xA5A5_5A5A_DEAD_BEEF);
        let pool: Vec<[u8; 32]> = (0..pool_size).map(|_| r.secret()).collect();
        let outsider = r.secret();
        for s in pool.iter().chain([&outsider]) {
            base.airdrop(&kp(s).pubkey(), 1_000 * LAMPORTS_PER_SOL).unwrap();
        }
        let auth = kp(&pool[0]);
        let (market, bump) = market_pda(c, &auth.pubkey());
        ok(send(&mut base, &auth, &[ix_init(c, &auth.pubkey(), &market, bump)], &[]));
        let acc = base.get_account(&market).unwrap();
        assert_eq!(acc.owner, c.pid);
        assert_eq!(acc.data.len(), c.l.market_size);
        assert!(acc.lamports >= base.minimum_balance_for_rent_exemption(c.l.market_size), "market rent exempt");
        let m = c.l.decode(&acc.data);
        assert_eq!(m.initialized, 1);
        assert_eq!(m.bump, bump);
        assert_eq!(m.authority, auth.pubkey());
        assert_eq!(m.next_order_id, 1, "order ids start at 1");
        assert_eq!((m.num_traders, m.total_trades, m.total_base_vol, m.total_quote_vol), (0, 0, 0, 0));
        assert_eq!((m.last_price, m.last_qty, m.last_side), (0, 0, 0));
        assert!(m.orders.is_empty() && m.traders.is_empty());
        World {
            c,
            seed,
            base,
            er: None,
            validator,
            market,
            model: m,
            pool,
            outsider,
            deposited: (0, 0),
            step: 0,
            trace: Vec::new(),
            stats: Stats::default(),
            nonce: 0,
            delegator: None,
            cu_limit: None,
        }
    }

    fn svm(&mut self) -> &mut LiteSVM {
        match self.er.as_mut() {
            Some(e) => e,
            None => &mut self.base,
        }
    }
    fn svm_ref(&self) -> &LiteSVM {
        self.er.as_ref().unwrap_or(&self.base)
    }
    fn layer(&self) -> &'static str {
        if self.er.is_some() { "ER" } else { "base" }
    }
    fn auth(&self) -> Keypair {
        kp(&self.pool[0])
    }
    fn who(&self, i: usize) -> Keypair {
        kp(&self.pool[i])
    }
    fn outsider(&self) -> Keypair {
        kp(&self.outsider)
    }
    fn bytes(&self) -> Vec<u8> {
        self.svm_ref().get_account(&self.market).unwrap().data
    }
    fn chain(&self) -> Market {
        self.c.l.decode(&self.bytes())
    }

    fn fail(&self, msg: String, logs: &[String]) -> ! {
        let tail: Vec<&String> = self.trace.iter().rev().take(12).collect::<Vec<_>>().into_iter().rev().collect();
        panic!(
            "[{} seed={} step={} layer={}] {msg}\nrecent ops:\n  {}\nprogram logs:\n  {}",
            self.c.name,
            self.seed,
            self.step,
            self.layer(),
            tail.iter().map(|s| s.as_str()).collect::<Vec<_>>().join("\n  "),
            logs.join("\n  ")
        )
    }

    /// Run `ixs`, compare with `expected` (new model or exact error), then re-check everything.
    fn run(&mut self, kind: &'static str, payer: &Keypair, ixs: Vec<Instruction>, fake: &[Address], expected: Result<Market, E>, what: String) -> Result<u64, E> {
        let before = self.bytes();
        let mut all = Vec::new();
        if let Some(u) = self.cu_limit {
            all.push(ix_cu_limit(u));
        }
        all.extend(ixs);
        let (res, logs) = exec(self.svm(), payer, &all, fake);
        self.trace.push(format!("{what} -> {res:?}"));
        match (&res, expected) {
            (Ok(cu), Ok(m)) => {
                self.model = m;
                self.stats.max_cu = self.stats.max_cu.max(*cu);
                *self.stats.ok.entry(kind).or_default() += 1;
            }
            (Err(e), Err(x)) if *e == x => {
                if self.bytes() != before {
                    self.fail(format!("rejected tx ({e:?}) mutated the market"), &logs);
                }
                *self.stats.rejected.entry(format!("{kind}:{e:?}")).or_default() += 1;
            }
            (got, exp) => {
                let exp = exp.map(|_| "Ok (state change)");
                self.fail(format!("{what}: program returned {got:?}, model expected {exp:?}"), &logs);
            }
        }
        let chain = self.chain();
        if chain != self.model {
            let d = diff(&chain, &self.model);
            self.fail(format!("{what}: decoded market != model\n{d}"), &logs);
        }
        let ctx = format!("[{} seed={} step={}] {what}", self.c.name, self.seed, self.step);
        check_invariants(&self.c.l, &chain, self.deposited, &ctx);
        res
    }

    // ---- typed operations --------------------------------------------------------------------

    fn register(&mut self, signer: &Keypair, auth_signs: bool, payer: &Keypair, trader: &Address, b: u64, q: u64) -> Result<u64, E> {
        let mut m = self.model.clone();
        let exp = if auth_signs {
            m.register(&self.c.l, &signer.pubkey(), trader, b, q).map(|_| m)
        } else {
            Err(E::MissingRequiredSignature)
        };
        let ix = ix_register(self.c, &signer.pubkey(), auth_signs, &self.market, trader, b, q);
        let what = format!("register(signer={}, signs={auth_signs}, trader={}, {b}, {q})", short(&signer.pubkey()), short(trader));
        // Deposits are the only op that changes per-asset totals; account for them before the check.
        let saved = self.deposited;
        if exp.is_ok() {
            self.deposited.0 += b as u128;
            self.deposited.1 += q as u128;
        }
        let r = self.run("register", payer, vec![ix], &[], exp, what);
        if r.is_err() {
            self.deposited = saved;
        }
        r
    }

    fn deposit(&mut self, trader: &Address, b: u64, q: u64) -> Result<u64, E> {
        let a = self.auth();
        self.register(&a, true, &a, trader, b, q)
    }

    fn place_as(&mut self, trader: &Keypair, signs: bool, side: u8, price: u64, qty: u64) -> Result<u64, E> {
        let mut m = self.model.clone();
        let mut info = PlaceInfo::default();
        let exp = if signs {
            m.place(&self.c.l, &trader.pubkey(), side, price, qty).map(|i| {
                info = i;
                m
            })
        } else {
            Err(E::MissingRequiredSignature)
        };
        let payer = if signs { trader.insecure_clone() } else { self.other_than(&trader.pubkey()) };
        let ix = ix_place(self.c, &trader.pubkey(), signs, &self.market, side, price, qty);
        let what = format!("place(trader={}, signs={signs}, side={side}, price={price}, qty={qty})", short(&trader.pubkey()));
        let r = self.run("place", &payer, vec![ix], &[], exp, what);
        if r.is_ok() {
            self.stats.fills += info.fills;
            self.stats.stp += info.stp;
            self.stats.rested += info.rested as u64;
            self.stats.refunds += info.refunded as u64;
        }
        r
    }

    fn place(&mut self, trader: &Keypair, side: u8, price: u64, qty: u64) -> Result<u64, E> {
        self.place_as(trader, true, side, price, qty)
    }

    fn cancel_as(&mut self, trader: &Keypair, signs: bool, id: u64) -> Result<u64, E> {
        let mut m = self.model.clone();
        let exp = if signs { m.cancel(&trader.pubkey(), id).map(|_| m) } else { Err(E::MissingRequiredSignature) };
        let payer = if signs { trader.insecure_clone() } else { self.other_than(&trader.pubkey()) };
        let ix = ix_cancel(self.c, &trader.pubkey(), signs, &self.market, id);
        let what = format!("cancel(trader={}, signs={signs}, id={id})", short(&trader.pubkey()));
        self.run("cancel", &payer, vec![ix], &[], exp, what)
    }

    /// A hostile transaction that must fail with exactly `err` and change nothing.
    fn reject(&mut self, kind: &'static str, payer: &Keypair, ixs: Vec<Instruction>, fake: &[Address], err: E, what: &str) {
        self.run(kind, payer, ixs, fake, Err(err), what.to_string()).ok();
    }

    fn other_than(&self, k: &Address) -> Keypair {
        let o = self.outsider();
        if o.pubkey() != *k { o } else { self.who(1) }
    }

    fn last_id(&self) -> u64 {
        self.model.next_order_id - 1
    }

    // ---- delegation lifecycle ------------------------------------------------------------------

    /// Delegate the market with `delegator` (any signer) on the base layer, move to the ER sim.
    fn delegate(&mut self, delegator: &[u8; 32]) {
        assert!(self.er.is_none());
        let d = kp(delegator);
        let c = self.c;
        let market = self.market;
        let v = self.validator.pubkey();
        // Non-signing payer: rejected.
        let a = self.auth();
        self.reject("delegate", &a, vec![ix_delegate(c, &d.pubkey(), false, &market, Some(v))], &[], E::MissingRequiredSignature, "delegate(non-signer payer)");
        // Validator flag set but data too short.
        let mut short_ix = ix_delegate(c, &d.pubkey(), true, &market, Some(v));
        short_ix.data.truncate(2 + 31);
        self.reject("delegate", &d, vec![short_ix], &[], E::InvalidInstructionData, "delegate(flag=1, 33 bytes)");

        let before = self.bytes();
        let (res, logs) = exec(&mut self.base, &d, &[ix_delegate(c, &d.pubkey(), true, &market, Some(v))], &[]);
        if let Err(e) = res {
            self.fail(format!("delegate by non-authority signer {} failed: {e:?}", short(&d.pubkey())), &logs);
        }
        let acc = self.base.get_account(&market).unwrap();
        assert_eq!(acc.owner, DLP_ID, "market owned by delegation program after delegate");
        assert_eq!(acc.data, before, "delegation keeps market bytes");
        let rec = self.base.get_account(&dlp_api::pda::delegation_record_pda_from_delegated_account(&market)).unwrap();
        assert_eq!(Address::try_from(&rec.data[8..40]).unwrap(), v, "validator in delegation record");
        assert_eq!(Address::try_from(&rec.data[40..72]).unwrap(), c.pid, "owner in delegation record");
        assert_eq!(u64::from_le_bytes(rec.data[88..96].try_into().unwrap()), u32::MAX as u64, "commit frequency u32::MAX");
        let meta = self.base.get_account(&dlp_api::pda::delegation_metadata_pda_from_delegated_account(&market)).unwrap();
        let seeds = borsh::to_vec(&vec![c.l.tag.to_vec(), self.model.authority.to_bytes().to_vec()]).unwrap();
        assert!(meta.data.windows(seeds.len()).any(|w| w == seeds.as_slice()), "seeds [tag, authority] in metadata");
        assert!(meta.data.windows(32).any(|w| w == d.pubkey().as_ref()), "delegator recorded as rent payer in metadata");
        let buf = self.base.get_account(&buffer_of(c, &market));
        assert!(buf.as_ref().is_none_or(|b| b.lamports == 0 && b.data.is_empty()), "buffer closed");
        self.trace.push(format!("delegate(by {}) -> Ok", short(&d.pubkey())));

        // Base layer now refuses trading (IllegalOwner) and re-delegation.
        if let Some(i) = (1..self.pool.len()).find(|i| self.model.find_trader(&self.who(*i).pubkey()).is_some()) {
            let t = self.who(i);
            self.reject("place", &t, vec![ix_place(c, &t.pubkey(), true, &market, 0, 1, 1)], &[], E::IllegalOwner, "base place while delegated");
        }
        let a = self.auth();
        self.reject("register", &a, vec![ix_register(c, &a.pubkey(), true, &market, &a.pubkey(), 1, 1)], &[], E::IllegalOwner, "base register while delegated");
        let o = self.outsider();
        self.reject("delegate", &o, vec![ix_delegate(c, &o.pubkey(), true, &market, None)], &[], E::IllegalOwner, "re-delegate while delegated");

        let mut er = er_layer_for(&c.pid, c.so);
        clone_account(&self.base, &mut er, &market, &c.pid);
        for s in self.pool.iter().chain([&self.outsider]) {
            er.airdrop(&kp(s).pubkey(), 1_000 * LAMPORTS_PER_SOL).unwrap();
        }
        self.er = Some(er);
        self.delegator = Some(*delegator);
        self.nonce = 0;
        take_intents();
    }

    /// Commit (or commit + undelegate) on the ER with `payer` (any signer).
    fn commit(&mut self, payer: &Keypair, undelegate: bool) {
        let c = self.c;
        let market = self.market;
        take_intents();
        let m = self.model.clone();
        let kind = if undelegate { "commit+undelegate" } else { "commit" };
        let r = self.run(kind, payer, vec![ix_commit(c, &payer.pubkey(), true, &market, undelegate)], &[], Ok(m), format!("{kind}(by {})", short(&payer.pubkey())));
        assert!(r.is_ok());
        let intents = take_intents();
        assert_eq!(intents.len(), 1, "one ScheduleIntentBundle CPI");
        assert_eq!(intents[0].data, oracle::intent_data(1, undelegate), "intent data");
        assert_eq!(
            intents[0].accounts,
            vec![(payer.pubkey(), true, true), (MAGIC_CONTEXT_ID, false, true), (market, false, true)],
            "intent accounts"
        );
        self.stats.commits += 1;
    }

    /// Validator settles the ER state on the base layer (real delegation program).
    fn settle(&mut self, undelegate: bool) {
        let er_acc = self.er.as_ref().unwrap().get_account(&self.market).unwrap();
        self.nonce += 1;
        let delegator = kp(self.delegator.as_ref().unwrap()).pubkey();
        let before = self.base.get_account(&delegator).unwrap().lamports;
        let res = self.validator.settle(&mut self.base, &self.market, &self.c.pid, er_acc.data.clone(), er_acc.lamports, self.nonce, undelegate, &delegator);
        let meta = res.unwrap_or_else(|f| self.fail(format!("validator settle failed {:?}", f.err), &f.meta.logs));
        let acc = self.base.get_account(&self.market).unwrap();
        assert_eq!(acc.data, er_acc.data, "base market == committed ER market");
        if undelegate {
            assert_eq!(acc.owner, self.c.pid, "market back with the program\n{}", meta.logs.join("\n"));
            let after = self.base.get_account(&delegator).unwrap().lamports;
            // The README promises a rent refund to the delegator; the real delegation program pays the
            // closed record/metadata rent into the fee vaults instead (see the dedicated test). Here we
            // only require that undelegation never charges the delegator.
            assert!(after >= before, "delegator charged on undelegation: {before} -> {after}");
            self.er = None;
            self.delegator = None;
        } else {
            assert_eq!(acc.owner, DLP_ID);
        }
        self.stats.settles += 1;
        self.trace.push(format!("settle(undelegate={undelegate}) -> Ok"));
    }
}

fn short(a: &Address) -> String {
    a.to_string()[..6].to_string()
}

// =============================================================================================
// Randomized stateful driver
// =============================================================================================

fn amount(r: &mut Rng, normal_max: u64) -> u64 {
    match r.below(100) {
        0..=4 => 0,
        5..=7 => u64::MAX - r.below(1000),
        _ => r.range(1, normal_max),
    }
}

fn price(r: &mut Rng, side: u8) -> u64 {
    match r.below(100) {
        0..=2 => 0,
        3..=5 => (1u64 << 32) + r.below(1 << 32),
        // Near the touch: frequent crossing, STP and partial fills.
        6..=45 => r.range(95, 105),
        // Deep, side-aware: mostly rests, fills the book and per-trader caps.
        46..=89 => if side == 0 { r.range(1, 94) } else { r.range(106, 200) },
        _ => r.range(1, 200),
    }
}

fn qty(r: &mut Rng) -> u64 {
    match r.below(100) {
        0..=2 => 0,
        3..=5 => (1u64 << 31) + r.below(1 << 33),
        6..=79 => r.range(1, 10),
        _ => r.range(11, 40),
    }
}

fn random_step(w: &mut World, r: &mut Rng) {
    let c = w.c;
    let market = w.market;
    let n = w.pool.len();
    match r.below(100) {
        // Authority credits a pool member (registers if new).
        0..=9 => {
            let t = w.who(r.below(n as u64) as usize).pubkey();
            let (b, q) = (amount(r, 1_000), amount(r, 100_000));
            w.deposit(&t, b, q).ok();
        }
        // Non-authority signer tries to credit (itself or someone).
        10..=12 => {
            let s = if r.chance(30) { w.outsider() } else { w.who(r.range(1, n as u64 - 1) as usize) };
            let t = if r.chance(50) { s.pubkey() } else { w.who(r.below(n as u64) as usize).pubkey() };
            w.register(&s, true, &s, &t, r.range(1, 1000), r.range(1, 1000)).ok();
        }
        // Authority listed but not signing.
        13..=14 => {
            let a = w.auth();
            let p = w.who(r.range(1, n as u64 - 1) as usize);
            let t = p.pubkey();
            w.register(&a, false, &p, &t, 5, 5).ok();
        }
        // Place by a pool member (registered or not), sometimes without signing.
        15..=66 => {
            // Skewed toward a few hot traders so per-trader caps (and capped partial fills) occur.
            let t = w.who(if r.chance(50) { r.below(3) } else { r.below(n as u64) } as usize);
            let side = if r.chance(5) { r.range(2, 255) as u8 } else { r.below(2) as u8 };
            let (p, q) = (price(r, side), qty(r));
            let signs = !r.chance(3);
            w.place_as(&t, signs, side, p, q).ok();
        }
        // Cancels: own, someone else's, unknown/inactive, unregistered, non-signer.
        67..=78 => {
            let kind = r.below(100);
            if !w.model.orders.is_empty() && kind < 55 {
                let o = w.model.orders[r.below(w.model.orders.len() as u64) as usize].clone();
                let owner = w.model.traders[o.trader_idx as usize].owner;
                let t = (0..n).map(|i| w.who(i)).find(|k| k.pubkey() == owner).unwrap();
                w.cancel_as(&t, true, o.order_id).ok();
            } else if !w.model.orders.is_empty() && kind < 75 {
                let o = w.model.orders[r.below(w.model.orders.len() as u64) as usize].clone();
                let t = w.who(r.below(n as u64) as usize);
                w.cancel_as(&t, true, o.order_id).ok();
            } else if kind < 90 {
                let id = if r.chance(50) { r.range(w.model.next_order_id, w.model.next_order_id + 50) } else { r.range(0, w.model.next_order_id) };
                let t = w.who(r.below(n as u64) as usize);
                w.cancel_as(&t, true, id).ok();
            } else if kind < 95 {
                let id = w.model.orders.first().map(|o| o.order_id).unwrap_or(1);
                let o = w.outsider();
                w.cancel_as(&o, true, id).ok();
            } else {
                let id = w.model.orders.first().map(|o| o.order_id).unwrap_or(1);
                let t = w.who(r.below(n as u64) as usize);
                w.cancel_as(&t, false, id).ok();
            }
        }
        // Malformed instructions.
        79..=86 => {
            let t = w.who(r.below(n as u64) as usize);
            let a = w.auth();
            let accs = vec![AccountMeta::new_readonly(t.pubkey(), true), AccountMeta::new(market, false)];
            match r.below(8) {
                0 => w.reject("malformed", &t, vec![Instruction::new_with_bytes(c.pid, &[], accs)], &[], E::InvalidInstructionData, "empty data"),
                1 => {
                    let mut d = vec![r.range(7, 195) as u8];
                    d.extend((0..r.below(20)).map(|i| i as u8));
                    w.reject("malformed", &t, vec![Instruction::new_with_bytes(c.pid, &d, accs)], &[], E::InvalidInstructionData, &format!("unknown opcode {}", d[0]))
                }
                2 => {
                    let mut d = data_place(r.below(2) as u8, 100, 1);
                    d.truncate(r.range(1, 17) as usize);
                    w.reject("malformed", &t, vec![Instruction::new_with_bytes(c.pid, &d, accs)], &[], E::InvalidInstructionData, &format!("short place {}B", d.len()))
                }
                3 => {
                    let mut d = data_cancel(1);
                    d.truncate(r.range(1, 8) as usize);
                    w.reject("malformed", &t, vec![Instruction::new_with_bytes(c.pid, &d, accs)], &[], E::InvalidInstructionData, &format!("short cancel {}B", d.len()))
                }
                4 => {
                    let mut ix = ix_register(c, &a.pubkey(), true, &market, &t.pubkey(), 1, 1);
                    ix.data.truncate(r.range(1, 16) as usize);
                    let what = format!("short register {}B", ix.data.len());
                    w.reject("malformed", &a, vec![ix], &[], E::InvalidInstructionData, &what)
                }
                5 => {
                    let ix = Instruction::new_with_bytes(c.pid, &data_place(0, 100, 1), vec![AccountMeta::new_readonly(t.pubkey(), true)]);
                    w.reject("malformed", &t, vec![ix], &[], E::NotEnoughAccountKeys, "place with 1 account")
                }
                6 => {
                    let mut ix = ix_register(c, &a.pubkey(), true, &market, &t.pubkey(), 1, 1);
                    ix.accounts.truncate(2);
                    w.reject("malformed", &a, vec![ix], &[], E::NotEnoughAccountKeys, "register with 2 accounts")
                }
                _ => {
                    let ix = Instruction::new_with_bytes(c.pid, &data_cancel(1), vec![]);
                    w.reject("malformed", &t, vec![ix], &[], E::NotEnoughAccountKeys, "cancel with 0 accounts")
                }
            }
        }
        // Bad market accounts.
        87..=94 => {
            let t = w.who(r.below(n as u64) as usize);
            let a = w.auth();
            match r.below(7) {
                0 => {
                    let mut ix = ix_place(c, &t.pubkey(), true, &market, 0, 100, 1);
                    ix.accounts[1].is_writable = false;
                    w.reject("badacct", &t, vec![ix], &[], E::InvalidAccountData, "place: read-only market")
                }
                1 => {
                    let mut ix = ix_cancel(c, &t.pubkey(), true, &market, 1);
                    ix.accounts[1].is_writable = false;
                    w.reject("badacct", &t, vec![ix], &[], E::InvalidAccountData, "cancel: read-only market")
                }
                2 => {
                    let mut ix = ix_register(c, &a.pubkey(), true, &market, &t.pubkey(), 1, 1);
                    ix.accounts[1].is_writable = false;
                    w.reject("badacct", &a, vec![ix], &[], E::InvalidAccountData, "register: read-only market")
                }
                3 => {
                    let ix = Instruction::new_with_bytes(c.pid, &data_place(0, 100, 1), vec![AccountMeta::new(t.pubkey(), true), AccountMeta::new(t.pubkey(), false)]);
                    w.reject("badacct", &t, vec![ix], &[], E::InvalidAccountData, "place: market = trader (duplicate)")
                }
                4 => {
                    let ix = Instruction::new_with_bytes(c.pid, &data_register(1, 1), vec![AccountMeta::new(a.pubkey(), true), AccountMeta::new(a.pubkey(), false), AccountMeta::new_readonly(t.pubkey(), false)]);
                    w.reject("badacct", &a, vec![ix], &[], E::InvalidAccountData, "register: market = authority (duplicate)")
                }
                5 => {
                    // Copy of the live market at another address, owned by someone else.
                    let owner = [SYSTEM_ID, DLP_ID, Address::new_from_array([7; 32])][r.below(3) as usize];
                    let fake = Address::new_from_array([0xFA; 32]);
                    let data = w.bytes();
                    w.svm().set_account(fake, Account { lamports: LAMPORTS_PER_SOL, data, owner, ..Default::default() }).unwrap();
                    let ixs = match r.below(3) {
                        0 => vec![ix_place(c, &t.pubkey(), true, &fake, 0, 100, 1)],
                        1 => vec![ix_cancel(c, &t.pubkey(), true, &fake, 1)],
                        _ => vec![ix_register(c, &a.pubkey(), true, &fake, &t.pubkey(), 1, 1)],
                    };
                    let payer = if ixs[0].data[0] == 1 { a } else { t };
                    w.reject("badacct", &payer, ixs, &[], E::IllegalOwner, &format!("op on market copy owned by {}", short(&owner)))
                }
                _ => {
                    // Program-owned account with the other config's size (as if created by the other binary).
                    let other = if c.l.market_size == 1280 { load_layout("vectors/clob_layout_large.json") } else { load_layout("vectors/clob_layout_default.json") };
                    let regs: Vec<(Address, u64, u64)> = w.model.traders.iter().take(other.max_traders).map(|t| (t.owner, 1_000, 1_000_000)).collect();
                    let data = other.forge(&w.model.authority, w.model.bump, &regs);
                    let fake = Address::new_from_array([0xFB; 32]);
                    w.svm().set_account(fake, Account { lamports: LAMPORTS_PER_SOL, data: data.clone(), owner: c.pid, ..Default::default() }).unwrap();
                    let ixs = match r.below(3) {
                        0 => vec![ix_place(c, &t.pubkey(), true, &fake, 0, 100, 1)],
                        1 => vec![ix_cancel(c, &t.pubkey(), true, &fake, 1)],
                        _ => vec![ix_register(c, &a.pubkey(), true, &fake, &t.pubkey(), 1, 1)],
                    };
                    let payer = if ixs[0].data[0] == 1 { a } else { t };
                    w.reject("badacct", &payer, ixs, &[], E::InvalidAccountData, "op on other-config-sized program-owned market");
                    assert_eq!(w.svm_ref().get_account(&fake).unwrap().data, data, "wrong-size market untouched");
                }
            }
        }
        // Unregistered outsider places.
        _ => {
            let o = w.outsider();
            let side = r.below(2) as u8;
            let (p, q) = (r.range(1, 200), r.range(1, 10));
            w.place(&o, side, p, q).ok();
        }
    }
}

fn run_random(c: &Cfg, seed: u64, base_steps: usize, er_steps: usize, after_steps: usize) -> Stats {
    let pool = (c.l.max_traders + 2).min(12);
    let mut w = World::new(c, seed, pool);
    let mut r = Rng(seed);
    for _ in 0..base_steps {
        w.step += 1;
        random_step(&mut w, &mut r);
    }
    // Any non-authority signer delegates.
    let delegator = if r.chance(50) { w.outsider } else { w.pool[r.range(1, pool as u64 - 1) as usize] };
    w.delegate(&delegator);
    for _ in 0..er_steps {
        w.step += 1;
        if r.chance(6) {
            let p = if r.chance(30) { w.outsider() } else { w.who(r.below(pool as u64) as usize) };
            if r.chance(15) {
                // Non-signing commit payer.
                let s = w.other_than(&p.pubkey());
                let market = w.market;
                w.reject("commit", &s, vec![ix_commit(c, &p.pubkey(), false, &market, false)], &[], E::MissingRequiredSignature, "commit(non-signer)");
            } else {
                w.commit(&p, false);
                if r.chance(50) {
                    w.settle(false);
                }
            }
        } else {
            random_step(&mut w, &mut r);
        }
    }
    let p = if r.chance(50) { w.outsider() } else { w.who(r.range(1, pool as u64 - 1) as usize) };
    w.commit(&p, true);
    w.settle(true);
    // Back on base: the decoded base account must equal the model.
    let chain = w.chain();
    assert_eq!(chain, w.model, "base after undelegation:\n{}", diff(&chain, &w.model));
    for _ in 0..after_steps {
        w.step += 1;
        random_step(&mut w, &mut r);
    }
    println!("[{} seed={seed}] steps={} stats={:#?}", c.name, w.step, w.stats);
    w.stats
}

fn run_seeds(c: &Cfg, seeds: &[u64]) {
    let (mut fills, mut stp, mut rest_full, mut refunds, mut overflow) = (0, 0, 0, 0, 0);
    for &s in seeds {
        let st = run_random(c, s, 120, 150, 40);
        fills += st.fills;
        stp += st.stp;
        refunds += st.refunds;
        rest_full += st.rejected.iter().filter(|(k, _)| k.as_str() == "place:AccountDataTooSmall").map(|(_, v)| v).sum::<u64>();
        overflow += st.rejected.iter().filter(|(k, _)| k.ends_with("ArithmeticOverflow")).map(|(_, v)| v).sum::<u64>();
    }
    println!("[{}] totals fills={fills} stp={stp} place-cannot-rest-rejects={rest_full} partial-fill-refunds={refunds} overflow-rejects={overflow}", c.name);
    assert!(fills > 0 && stp > 0 && overflow > 0, "random runs must exercise fills, STP and overflow");
    if c.name == "default" {
        assert!(rest_full > 0 && refunds > 0, "default-config random runs must hit full book / per-trader cap and partial-fill refunds");
    }
}

#[test]
fn stateful_random_default() {
    run_seeds(&cfg_default(), &[1, 2, 3, 4]);
}

#[test]
fn stateful_random_large() {
    run_seeds(&cfg_large(), &[11, 12, 13]);
}

// =============================================================================================
// Targeted hostile tests
// =============================================================================================

fn both() -> [Cfg; 2] {
    [cfg_default(), cfg_large()]
}

/// World with `k` funded, registered traders (pool indices 1..=k).
fn world_with_traders(c: &Cfg, seed: u64, k: usize) -> World<'_> {
    let mut w = World::new(c, seed, k + 1);
    for i in 1..=k {
        let t = w.who(i).pubkey();
        w.deposit(&t, 1_000_000, 1_000_000_000).unwrap();
    }
    w
}

#[test]
fn self_trade_cancels_maker_and_never_crosses() {
    for c in &both() {
        let mut w = world_with_traders(c, 21, 2);
        let (a, b) = (w.who(1), w.who(2));
        w.place(&a, 1, 100, 5).unwrap(); // id1 A ask 100
        w.place(&a, 1, 101, 5).unwrap(); // id2 A ask 101
        w.place(&a, 0, 90, 5).unwrap(); // id3 A bid 90
        w.place(&b, 1, 100, 3).unwrap(); // id4 B ask 100
        let a_before = w.model.traders[0].clone();
        // A bids 101 x4: id1 (own, best by id) is STP-cancelled, id4 fills 3 @100, id2 (own) cancelled, 1 rests.
        w.place(&a, 0, 101, 4).unwrap();
        let m = w.chain();
        assert_eq!(m.total_trades, 1);
        assert_eq!((m.last_price, m.last_qty, m.last_side), (100, 3, 0));
        let mut ids: Vec<(u64, u8, u64, u64)> = m.orders.iter().map(|o| (o.order_id, o.side, o.price, o.remaining)).collect();
        ids.sort();
        assert_eq!(ids, vec![(3, 0, 90, 5), (5, 0, 101, 1)], "book after STP");
        let ta = &m.traders[0];
        assert_eq!(ta.base_locked, 0, "STP-cancelled asks unlocked");
        assert_eq!(ta.base_free, a_before.base_free + 10 + 3);
        assert_eq!(ta.quote_locked, 90 * 5 + 101);
        assert_eq!(ta.quote_free, a_before.quote_free - 101 * 4 + 3, "price improvement refunded");
        // Ask side: A asks 90 against own bids only -> both cancelled, nothing fills, ask rests.
        w.place(&a, 1, 90, 2).unwrap();
        let m = w.chain();
        assert_eq!(m.total_trades, 1);
        assert_eq!(m.orders.len(), 1);
        assert_eq!((m.orders[0].side, m.orders[0].price, m.orders[0].remaining), (1, 90, 2));
        assert_eq!(m.traders[0].quote_locked, 0);
    }
}

#[test]
fn price_time_priority_maker_price_and_improvement() {
    for c in &both() {
        let mut w = world_with_traders(c, 22, 5);
        let (a, b, cc, d) = (w.who(1), w.who(2), w.who(3), w.who(4));
        w.place(&b, 1, 105, 2).unwrap(); // id1
        w.place(&cc, 1, 103, 2).unwrap(); // id2
        w.place(&d, 1, 103, 2).unwrap(); // id3
        w.place(&b, 1, 103, 1).unwrap(); // id4
        let qa = w.model.traders[0].quote_free;
        w.place(&a, 0, 105, 6).unwrap();
        let m = w.chain();
        assert_eq!(m.total_trades, 4);
        assert_eq!(m.total_base_vol, 6);
        assert_eq!(m.total_quote_vol, 2 * 103 + 2 * 103 + 103 + 105);
        assert_eq!((m.last_price, m.last_qty), (105, 1));
        assert_eq!(m.traders[0].quote_free, qa - 620, "taker pays maker prices only");
        assert_eq!(m.traders[0].quote_locked, 0);
        assert_eq!(m.orders.len(), 1);
        assert_eq!((m.orders[0].order_id, m.orders[0].remaining), (1, 1));
        // Ask taker: bids 95 (id5, C), 97 (id6, D), 97 (id7, B). Ask 94 x4 fills id6, id7, then id5 @ maker prices.
        let e = w.who(5);
        w.cancel_as(&b, true, 1).unwrap();
        w.place(&cc, 0, 95, 3).unwrap();
        w.place(&d, 0, 97, 1).unwrap();
        w.place(&b, 0, 97, 2).unwrap();
        let qe = w.model.traders[4].quote_free;
        w.place(&e, 1, 94, 4).unwrap();
        let m = w.chain();
        assert_eq!(m.traders[4].quote_free, qe + 97 + 2 * 97 + 95, "ask taker receives maker prices");
        assert_eq!((m.last_price, m.last_qty, m.last_side), (95, 1, 1));
        assert_eq!(m.orders.len(), 1);
        assert_eq!((m.orders[0].price, m.orders[0].remaining), (95, 2));
    }
}

#[test]
fn notional_and_balance_overflow_rejected() {
    for c in &both() {
        let mut w = world_with_traders(c, 23, 3);
        let (a, b, d) = (w.who(1), w.who(2), w.who(3));
        // price * qty overflows u64.
        assert_eq!(w.place(&a, 0, 1 << 32, 1 << 32), Err(E::ArithmeticOverflow));
        assert_eq!(w.place(&a, 1, u64::MAX, 2), Err(E::ArithmeticOverflow));
        assert_eq!(w.place(&a, 0, u64::MAX / 2 + 1, 2), Err(E::ArithmeticOverflow));
        // Fits but unfunded.
        assert_eq!(w.place(&a, 0, 1 << 32, 1 << 31), Err(E::InsufficientFunds));
        // Deposit overflow.
        let ap = a.pubkey();
        assert_eq!(w.deposit(&ap, 0, u64::MAX), Err(E::ArithmeticOverflow));
        assert_eq!(w.deposit(&ap, u64::MAX, 0), Err(E::ArithmeticOverflow));
        let dp = d.pubkey();
        let have = w.model.traders[2].quote_free;
        w.deposit(&dp, 0, u64::MAX - have).unwrap();
        // D locks all its quote in one bid at u64::MAX.
        w.place(&d, 0, u64::MAX, 1).unwrap();
        assert_eq!(w.chain().traders[2].quote_locked, u64::MAX);
        // B already has quote; receiving u64::MAX overflows its quoteFree -> whole tx rejected.
        assert_eq!(w.place(&b, 1, 1, 1), Err(E::ArithmeticOverflow));
        // A seller with zero quote can take it.
        let s = w.outsider();
        let sp = s.pubkey();
        w.deposit(&sp, 1, 0).unwrap();
        w.place(&s, 1, 1, 1).unwrap();
        let m = w.chain();
        assert_eq!(m.traders[3].quote_free, u64::MAX);
        assert_eq!(m.last_price, u64::MAX);
        assert_eq!(m.total_quote_vol, u64::MAX);
        // Any further trade volume overflows totalQuoteVol.
        w.place(&a, 1, 10, 1).unwrap();
        assert_eq!(w.place(&b, 0, 10, 1), Err(E::ArithmeticOverflow), "totalQuoteVol overflow must reject");
    }
}

#[test]
fn zero_price_qty_and_bad_side_rejected() {
    for c in &both() {
        let mut w = world_with_traders(c, 24, 1);
        let a = w.who(1);
        for (side, p, q) in [(0, 0, 1), (1, 0, 1), (0, 1, 0), (1, 1, 0), (2, 100, 1), (255, 100, 1), (7, 0, 0)] {
            assert_eq!(w.place(&a, side, p, q), Err(E::InvalidArgument), "side={side} price={p} qty={q}");
        }
    }
}

#[test]
fn cancel_hostile() {
    for c in &both() {
        let mut w = world_with_traders(c, 25, 2);
        let (a, b) = (w.who(1), w.who(2));
        w.place(&a, 0, 50, 2).unwrap();
        let id = w.last_id();
        assert_eq!(w.cancel_as(&b, true, id), Err(E::MissingRequiredSignature), "cancel other's order");
        assert_eq!(w.cancel_as(&a, false, id), Err(E::MissingRequiredSignature), "non-signer");
        let o = w.outsider();
        assert_eq!(w.cancel_as(&o, true, id), Err(E::UninitializedAccount), "unregistered signer");
        assert_eq!(w.cancel_as(&a, true, 0), Err(E::InvalidArgument));
        assert_eq!(w.cancel_as(&a, true, 999), Err(E::InvalidArgument));
        assert_eq!(w.cancel_as(&a, true, u64::MAX), Err(E::InvalidArgument));
        w.cancel_as(&a, true, id).unwrap();
        assert_eq!(w.cancel_as(&a, true, id), Err(E::InvalidArgument), "double cancel");
        // Fully filled order id is inactive.
        w.place(&a, 1, 60, 1).unwrap();
        let fid = w.last_id();
        w.place(&b, 0, 60, 1).unwrap();
        assert_eq!(w.cancel_as(&a, true, fid), Err(E::InvalidArgument), "cancel filled order");
        // Non-signer place by a registered trader.
        assert_eq!(w.place_as(&a, false, 0, 10, 1), Err(E::MissingRequiredSignature));
    }
}

#[test]
fn bad_market_accounts() {
    for c in &both() {
        let mut w = world_with_traders(c, 26, 2);
        let (t, a) = (w.who(1), w.auth());
        let market = w.market;
        w.place(&t, 0, 10, 1).unwrap();
        let id = w.last_id();
        // Read-only market.
        for (payer, mut ix) in [
            (t.insecure_clone(), ix_place(c, &t.pubkey(), true, &market, 0, 10, 1)),
            (t.insecure_clone(), ix_cancel(c, &t.pubkey(), true, &market, id)),
            (a.insecure_clone(), ix_register(c, &a.pubkey(), true, &market, &t.pubkey(), 1, 1)),
            (a.insecure_clone(), ix_delegate(c, &a.pubkey(), true, &market, None)),
        ] {
            ix.accounts[1].is_writable = false;
            let what = format!("read-only market op {}", ix.data[0]);
            w.reject("badacct", &payer, vec![ix], &[], E::InvalidAccountData, &what);
        }
        // Duplicates.
        let dup_place = Instruction::new_with_bytes(c.pid, &data_place(0, 10, 1), vec![AccountMeta::new(t.pubkey(), true), AccountMeta::new(t.pubkey(), false)]);
        w.reject("badacct", &t, vec![dup_place], &[], E::InvalidAccountData, "place dup");
        let dup_cancel = Instruction::new_with_bytes(c.pid, &data_cancel(id), vec![AccountMeta::new(t.pubkey(), true), AccountMeta::new(t.pubkey(), false)]);
        w.reject("badacct", &t, vec![dup_cancel], &[], E::InvalidAccountData, "cancel dup");
        let dup_reg = Instruction::new_with_bytes(c.pid, &data_register(1, 1), vec![AccountMeta::new(a.pubkey(), true), AccountMeta::new(a.pubkey(), false), AccountMeta::new_readonly(t.pubkey(), false)]);
        w.reject("badacct", &a, vec![dup_reg], &[], E::InvalidAccountData, "register market=authority");
        let dup_reg2 = Instruction::new_with_bytes(c.pid, &data_register(1, 1), vec![AccountMeta::new(a.pubkey(), true), AccountMeta::new(market, false), AccountMeta::new(market, false)]);
        w.reject("badacct", &a, vec![dup_reg2], &[], E::InvalidAccountData, "register trader=market");
        let mut dup_del = ix_delegate(c, &a.pubkey(), true, &market, None);
        dup_del.accounts[1] = AccountMeta::new(a.pubkey(), false);
        w.reject("badacct", &a, vec![dup_del], &[], E::InvalidAccountData, "delegate market=payer");
        // Market signer as the trader (PDA forged as signer) duplicates market -> rejected.
        let ix = Instruction::new_with_bytes(c.pid, &data_place(0, 10, 1), vec![AccountMeta::new(market, true), AccountMeta::new(market, false)]);
        w.reject("badacct", &t, vec![ix], &[market], E::InvalidAccountData, "place trader=market (forged signer)");
        // Authority registering itself (trader == authority) is allowed.
        let ap = a.pubkey();
        w.deposit(&ap, 5, 5).unwrap();
        // Wrong owner: copies of the live market.
        for owner in [SYSTEM_ID, DLP_ID, Address::new_from_array([9; 32]), cfg_other(c).pid] {
            let fake = Address::new_unique();
            let data = w.bytes();
            w.base.set_account(fake, Account { lamports: LAMPORTS_PER_SOL, data, owner, ..Default::default() }).unwrap();
            for (payer, ix) in [
                (t.insecure_clone(), ix_place(c, &t.pubkey(), true, &fake, 0, 10, 1)),
                (t.insecure_clone(), ix_cancel(c, &t.pubkey(), true, &fake, id)),
                (a.insecure_clone(), ix_register(c, &a.pubkey(), true, &fake, &t.pubkey(), 1, 1)),
            ] {
                let what = format!("op {} on market owned by {owner}", ix.data[0]);
                w.reject("badacct", &payer, vec![ix], &[], E::IllegalOwner, &what);
            }
        }
        // Canonical market reassigned to another owner (set directly): IllegalOwner, untouched.
        let mut acc = w.base.get_account(&market).unwrap();
        let saved = acc.clone();
        acc.owner = SYSTEM_ID;
        w.base.set_account(market, acc).unwrap();
        let (res, _) = exec(&mut w.base, &t, &[ix_place(c, &t.pubkey(), true, &market, 0, 10, 1)], &[]);
        assert_eq!(res, Err(E::IllegalOwner));
        w.base.set_account(market, saved).unwrap();
        // Program-owned, right size but uninitialized account.
        let fake = Address::new_unique();
        w.base.set_account(fake, Account { lamports: LAMPORTS_PER_SOL, data: vec![0; c.l.market_size], owner: c.pid, ..Default::default() }).unwrap();
        let (res, _) = exec(&mut w.base, &t, &[ix_place(c, &t.pubkey(), true, &fake, 0, 10, 1)], &[]);
        assert_eq!(res, Err(E::UninitializedAccount), "uninitialized market");
        let (res, _) = exec(&mut w.base, &a, &[ix_register(c, &a.pubkey(), true, &fake, &t.pubkey(), 1, 1)], &[]);
        assert!(res.is_err(), "register on uninitialized market must fail");
        assert_eq!(w.base.get_account(&fake).unwrap().data, vec![0; c.l.market_size]);
        // The live market still matches the model.
        assert_eq!(w.chain(), w.model);
    }
}

fn cfg_other(c: &Cfg) -> Cfg {
    if c.name == "default" { cfg_large() } else { cfg_default() }
}

#[test]
fn market_from_other_config_rejected() {
    for (a_cfg, b_cfg) in [(cfg_default(), cfg_large()), (cfg_large(), cfg_default())] {
        // A legit market created by binary A.
        let mut w = world_with_traders(&a_cfg, 27, 2);
        let t = w.who(1);
        w.place(&t, 0, 10, 1).unwrap();
        let a_bytes = w.bytes();
        let auth = w.auth();
        // Binary B deployed alongside; B's canonical market PDA for the same authority holds A's bytes,
        // owned by B (single fault: size).
        w.base.add_program(b_cfg.pid, &program_bytes(b_cfg.so)).unwrap();
        let (b_market, b_bump) = market_pda(&b_cfg, &auth.pubkey());
        let mut forged = a_bytes.clone();
        forged[a_cfg.l.hdr("bump", "u8")] = b_bump;
        w.base.set_account(b_market, Account { lamports: 10 * LAMPORTS_PER_SOL, data: forged.clone(), owner: b_cfg.pid, ..Default::default() }).unwrap();
        let cases: Vec<(Keypair, Instruction, &str)> = vec![
            (t.insecure_clone(), ix_place(&b_cfg, &t.pubkey(), true, &b_market, 0, 10, 1), "place"),
            (t.insecure_clone(), ix_cancel(&b_cfg, &t.pubkey(), true, &b_market, 1), "cancel"),
            (auth.insecure_clone(), ix_register(&b_cfg, &auth.pubkey(), true, &b_market, &t.pubkey(), 1, 1), "register"),
            (auth.insecure_clone(), ix_delegate(&b_cfg, &auth.pubkey(), true, &b_market, None), "delegate"),
        ];
        for (payer, ix, name) in cases {
            let (res, logs) = exec(&mut w.base, &payer, &[ix], &[]);
            assert_eq!(res, Err(E::InvalidAccountData), "{} market passed to {} binary: {name}\n{}", a_cfg.name, b_cfg.name, logs.join("\n"));
            assert_eq!(w.base.get_account(&b_market).unwrap().data, forged, "{name} mutated foreign market");
        }
        // The A-owned market itself passed to binary B: rejected (owner or size), untouched.
        let (res, _) = exec(&mut w.base, &t, &[ix_place(&b_cfg, &t.pubkey(), true, &w.market, 0, 10, 1)], &[]);
        assert!(matches!(res, Err(E::IllegalOwner) | Err(E::InvalidAccountData)), "A market to B binary: {res:?}");
        // Commit on the ER sim with binary B over A-sized bytes.
        let mut er = er_layer_for(&b_cfg.pid, b_cfg.so);
        er.set_account(b_market, Account { lamports: 10 * LAMPORTS_PER_SOL, data: forged.clone(), owner: b_cfg.pid, ..Default::default() }).unwrap();
        let p = funded(&mut er);
        take_intents();
        for undel in [false, true] {
            let (res, _) = exec(&mut er, &p, &[ix_commit(&b_cfg, &p.pubkey(), true, &b_market, undel)], &[]);
            assert_eq!(res, Err(E::InvalidAccountData), "commit(undelegate={undel}) on other-config market");
        }
        assert!(take_intents().is_empty(), "no intent scheduled for foreign market");
        // Upgrade scenario: program A's id now runs binary B. The old market must be refused.
        w.base.add_program(a_cfg.pid, &program_bytes(b_cfg.so)).unwrap();
        let mkt = w.market;
        let before = w.bytes();
        let ixs = [
            (t.insecure_clone(), ix_place(&a_cfg, &t.pubkey(), true, &mkt, 0, 10, 1)),
            (t.insecure_clone(), ix_cancel(&a_cfg, &t.pubkey(), true, &mkt, 1)),
            (auth.insecure_clone(), ix_register(&a_cfg, &auth.pubkey(), true, &mkt, &t.pubkey(), 1, 1)),
        ];
        for (payer, ix) in ixs {
            let (res, _) = exec(&mut w.base, &payer, &[ix], &[]);
            assert_eq!(res, Err(E::InvalidAccountData), "{} market under upgraded {} binary", a_cfg.name, b_cfg.name);
        }
        assert_eq!(w.bytes(), before);
    }
}

#[test]
fn corrupted_num_traders_rejected() {
    for c in &both() {
        let mut w = world_with_traders(c, 28, 2);
        let (t, a) = (w.who(1), w.auth());
        w.place(&t, 0, 10, 1).unwrap();
        let id = w.last_id();
        let market = w.market;
        let off = c.l.hdr("numTraders", "u64");
        let good = w.base.get_account(&market).unwrap();
        for bad in [c.l.max_traders as u64 + 1, c.l.max_traders as u64 + 7, 255, 256, 1 << 32, 1 << 63, u64::MAX] {
            let mut acc = good.clone();
            acc.data[off..off + 8].copy_from_slice(&bad.to_le_bytes());
            let corrupted = acc.data.clone();
            w.base.set_account(market, acc).unwrap();
            for (payer, ix, name) in [
                (t.insecure_clone(), ix_place(c, &t.pubkey(), true, &market, 0, 10, 1), "place"),
                (t.insecure_clone(), ix_cancel(c, &t.pubkey(), true, &market, id), "cancel"),
                (a.insecure_clone(), ix_register(c, &a.pubkey(), true, &market, &t.pubkey(), 1, 1), "register existing"),
                (a.insecure_clone(), ix_register(c, &a.pubkey(), true, &market, &Address::new_unique(), 1, 1), "register new"),
            ] {
                let (res, logs) = exec(&mut w.base, &payer, &[ix], &[]);
                assert_eq!(res, Err(E::InvalidAccountData), "{} numTraders={bad}: {name}\n{}", c.name, logs.join("\n"));
                assert_eq!(w.base.get_account(&market).unwrap().data, corrupted, "{name} mutated corrupted market");
            }
        }
        // numTraders == max is valid state (fill it legitimately), one more registration is refused.
        w.base.set_account(market, good).unwrap();
        for _ in w.model.traders.len()..c.l.max_traders {
            let k = Address::new_unique();
            w.deposit(&k, 1, 1).unwrap();
        }
        assert_eq!(w.chain().num_traders, c.l.max_traders as u64);
        let k = Address::new_unique();
        assert_eq!(w.deposit(&k, 1, 1), Err(E::AccountDataTooSmall), "register past maxTraders");
        let tp = t.pubkey();
        w.deposit(&tp, 1, 1).unwrap();
        w.place(&t, 1, 1000, 1).unwrap();
    }
}

#[test]
fn book_caps_partial_fill_refund_and_unfilled_rejection() {
    for c in &both() {
        let per = c.l.per_trader;
        let max = c.l.max_orders;
        let makers = max.div_ceil(per);
        let mut w = world_with_traders(c, 29, makers + 3);
        let ask_hi = 10_000u64;
        // Fill the book: even makers bid low, odd makers ask high; never crossing.
        let mut placed = 0;
        for i in 1..=makers {
            let t = w.who(i);
            for j in 0..per {
                if placed == max {
                    break;
                }
                if i % 2 == 1 {
                    w.place(&t, 0, 100 + (i * per + j) as u64, 2).unwrap();
                } else {
                    w.place(&t, 1, ask_hi + (i * per + j) as u64, 2).unwrap();
                }
                placed += 1;
            }
        }
        assert_eq!(w.chain().orders.len(), max, "book full");
        // Per-trader cap: maker 1 at cap, non-crossing order is refused.
        let m1 = w.who(1);
        let m1_count = w.model.orders.iter().filter(|o| o.trader_idx == 0).count();
        assert_eq!(m1_count, per);
        // Book full, newcomer non-crossing -> AccountDataTooSmall (bid and ask).
        let x = w.who(makers + 1);
        assert_eq!(w.place(&x, 0, 1, 1), Err(E::AccountDataTooSmall), "full book bid");
        assert_eq!(w.place(&x, 1, 1_000_000, 1), Err(E::AccountDataTooSmall), "full book ask");
        assert_eq!(w.place(&m1, 0, 1, 1), Err(E::AccountDataTooSmall), "cap + full");
        // Crossing a full book: fully consume best ask (2), remainder rests in the freed slot.
        let best_ask = w.model.orders.iter().filter(|o| o.side == 1).map(|o| o.price).min().unwrap();
        w.place(&x, 0, best_ask, 3).unwrap();
        let m = w.chain();
        assert_eq!(m.orders.len(), max, "freed slot reused");
        assert!(m.orders.iter().any(|o| o.trader_idx as usize == makers && o.side == 0 && o.remaining == 1 && o.orig_qty == 3));
        // Maker 1 (at cap) crosses the best bid with more than available: partial fill, remainder refunded.
        let best_bid = w.model.orders.iter().filter(|o| o.side == 0 && o.trader_idx != 0).max_by_key(|o| (o.price, std::cmp::Reverse(o.order_id))).cloned().unwrap();
        // Make sure no own bid crosses (maker 1's bids are lower ids but may be higher prices): use maker 3 if needed.
        let own_cross = w.model.orders.iter().any(|o| o.trader_idx == 0 && o.side == 0 && o.price >= best_bid.price);
        let (taker, tidx) = if own_cross { (w.who(3), 2usize) } else { (m1.insecure_clone(), 0usize) };
        let tcount = w.model.orders.iter().filter(|o| o.trader_idx as usize == tidx).count();
        if tcount == per {
            let before = w.model.traders[tidx].clone();
            w.place(&taker, 1, best_bid.price, best_bid.remaining + 5).unwrap();
            let after = &w.chain().traders[tidx];
            assert_eq!(after.base_locked, before.base_locked, "partial-fill remainder unlocked");
            assert_eq!(after.base_free, before.base_free - best_bid.remaining);
            assert!(w.stats.refunds >= 1);
        }
        // Fully unfilled + capped: rejected even though a slot is free now.
        let cap_trader = (0..w.model.traders.len()).find(|i| w.model.orders.iter().filter(|o| o.trader_idx as usize == *i).count() == per);
        if let Some(ci) = cap_trader {
            let k = w.who(ci + 1);
            assert_eq!(w.place(&k, 0, 1, 1), Err(E::AccountDataTooSmall), "per-trader cap, unfilled");
        }
        // Newcomer z, at cap via resting orders, crosses with remainder: refunded.
        let z = w.who(makers + 2);
        let zi = w.model.find_trader(&z.pubkey()).unwrap();
        // Free capacity for z by sweeping its cap: place `per` deep bids after freeing slots.
        while w.model.orders.len() + per > max {
            let o = w.model.orders.iter().find(|o| o.trader_idx as usize != zi).cloned().unwrap();
            let owner = w.who(o.trader_idx as usize + 1);
            w.cancel_as(&owner, true, o.order_id).unwrap();
        }
        for j in 0..per {
            w.place(&z, 0, 1 + j as u64, 1).unwrap();
        }
        let ask = w.model.orders.iter().filter(|o| o.side == 1).min_by_key(|o| (o.price, o.order_id)).cloned().unwrap();
        let zb = w.model.traders[zi].clone();
        w.place(&z, 0, ask.price, ask.remaining + 7).unwrap();
        let za = &w.chain().traders[zi];
        assert_eq!(za.quote_locked, zb.quote_locked, "remainder collateral refunded");
        assert_eq!(za.quote_free, zb.quote_free - ask.remaining * ask.price);
        assert_eq!(za.base_free, zb.base_free + ask.remaining);
    }
}

#[test]
fn large_sweep_compute_units() {
    // Worst-case matching: a full large book (128 asks from 8 makers) swept by one taker:
    // 128 fills, each rescanning all 128 slots. Measured at the default budget and at 1.4M.
    let c = cfg_large();
    let per = c.l.per_trader;
    let mut w = world_with_traders(&c, 30, 9);
    for i in 1..=8 {
        let t = w.who(i);
        for j in 0..per {
            w.place(&t, 1, 1_000 + (i * per + j) as u64, 1).unwrap();
        }
    }
    assert_eq!(w.chain().orders.len(), c.l.max_orders);
    let x = w.who(9);
    let mut probe_svm = w.base.clone();
    let (probe, logs) = exec(&mut probe_svm, &x, &[ix_place(&c, &x.pubkey(), true, &w.market, 0, 100_000, 128)], &[]);
    println!("large 128-fill sweep at default CU budget: {probe:?} ({})", logs.iter().find(|l| l.contains("consumed")).cloned().unwrap_or_default());
    w.cu_limit = Some(1_400_000);
    let cu = w.place(&x, 0, 100_000, 128).unwrap();
    println!("large 128-fill sweep consumed {cu} CU");
    let m = w.chain();
    assert_eq!(m.total_trades, 128);
    assert!(m.orders.is_empty(), "book swept clean");
    // Same sweep with STP: taker owns half the crossing asks (cancel-maker for each of them).
    let mut w = world_with_traders(&c, 34, 9);
    for i in 1..=8 {
        let t = w.who(i);
        for j in 0..per {
            w.place(&t, 1, 1_000 + (i * per + j) as u64, 1).unwrap();
        }
    }
    let t1 = w.who(1);
    w.cu_limit = Some(1_400_000);
    let cu = w.place(&t1, 0, 100_000, 200).unwrap();
    println!("large sweep with 16 STP cancels + 112 fills consumed {cu} CU");
    assert!(w.chain().orders.iter().all(|o| o.side == 0 && o.trader_idx == 0));
}

#[test]
fn large_max_traders() {
    let c = cfg_large();
    let mut w = World::new(&c, 31, 2);
    let mut keys = Vec::new();
    for _ in 0..c.l.max_traders {
        let k = Address::new_unique();
        w.deposit(&k, 3, 4).unwrap();
        keys.push(k);
    }
    assert_eq!(w.chain().num_traders, 64);
    let k = Address::new_unique();
    assert_eq!(w.deposit(&k, 1, 1), Err(E::AccountDataTooSmall));
    w.deposit(&keys[63], 1, 1).unwrap();
    w.deposit(&keys[0], 1, 1).unwrap();
    assert_eq!(w.chain().traders[63].base_free, 4);
}

#[test]
fn init_market_hostile() {
    for c in &both() {
        let mut base = base_layer_for(&c.pid, c.so);
        let payer = funded(&mut base);
        let (market, bump) = market_pda(c, &payer.pubkey());
        let cases: Vec<(Instruction, E, &str)> = vec![
            (ix_init(c, &payer.pubkey(), &market, bump.wrapping_sub(1)), E::InvalidSeeds, "non-canonical bump"),
            (ix_init(c, &payer.pubkey(), &market_pda(c, &Address::new_unique()).0, bump), E::InvalidSeeds, "other authority's PDA"),
            (ix_init(c, &payer.pubkey(), &market_pda(&cfg_other(c), &payer.pubkey()).0, bump), E::InvalidSeeds, "other config tag PDA"),
            (
                {
                    let mut ix = ix_init(c, &payer.pubkey(), &market, bump);
                    ix.accounts[2] = AccountMeta::new_readonly(Address::new_unique(), false);
                    ix
                },
                E::IncorrectProgramId,
                "wrong system program",
            ),
            (
                {
                    let mut ix = ix_init(c, &payer.pubkey(), &market, bump);
                    ix.accounts[1].is_writable = false;
                    ix
                },
                E::InvalidAccountData,
                "read-only market",
            ),
            (
                {
                    let mut ix = ix_init(c, &payer.pubkey(), &market, bump);
                    ix.data.truncate(1);
                    ix
                },
                E::InvalidInstructionData,
                "missing bump",
            ),
            (
                {
                    let mut ix = ix_init(c, &payer.pubkey(), &market, bump);
                    ix.accounts.truncate(2);
                    ix
                },
                E::NotEnoughAccountKeys,
                "2 accounts",
            ),
        ];
        for (ix, err, name) in cases {
            let (res, logs) = exec(&mut base, &payer, &[ix], &[]);
            assert_eq!(res, Err(err), "{}: {name}\n{}", c.name, logs.join("\n"));
        }
        // Non-signer payer.
        let other = funded(&mut base);
        let mut ix = ix_init(c, &payer.pubkey(), &market, bump);
        ix.accounts[0].is_signer = false;
        let (res, _) = exec(&mut base, &other, &[ix], &[]);
        assert_eq!(res, Err(E::MissingRequiredSignature), "non-signer payer");
        assert!(base.get_account(&market).is_none_or(|a| a.data.is_empty()));
        // Pre-funded address is fine.
        let rent0 = base.minimum_balance_for_rent_exemption(0);
        base.airdrop(&market, rent0 + 12_345).unwrap();
        let (res, logs) = exec(&mut base, &payer, &[ix_init(c, &payer.pubkey(), &market, bump)], &[]);
        assert!(res.is_ok(), "init with prefunded PDA: {res:?}\n{}", logs.join("\n"));
        let acc = base.get_account(&market).unwrap();
        assert_eq!((acc.owner, acc.data.len()), (c.pid, c.l.market_size));
        assert!(acc.lamports >= base.minimum_balance_for_rent_exemption(c.l.market_size));
        let (res, _) = exec(&mut base, &payer, &[ix_init(c, &payer.pubkey(), &market, bump)], &[]);
        assert_eq!(res, Err(E::AccountAlreadyInitialized), "re-init");
        // Another payer cannot init someone else's PDA.
        let (res, _) = exec(&mut base, &other, &[ix_init(c, &other.pubkey(), &market, bump)], &[]);
        assert!(res.is_err(), "init at another authority's market");
        // Empty data / unknown opcode at the top level.
        let (res, _) = exec(&mut base, &payer, &[Instruction::new_with_bytes(c.pid, &[], vec![AccountMeta::new(payer.pubkey(), true)])], &[]);
        assert_eq!(res, Err(E::InvalidInstructionData));
        let (res, _) = exec(&mut base, &payer, &[Instruction::new_with_bytes(c.pid, &[7], vec![AccountMeta::new(payer.pubkey(), true), AccountMeta::new(market, false), AccountMeta::new(market, false), AccountMeta::new(market, false)])], &[]);
        assert_eq!(res, Err(E::InvalidInstructionData));
    }
}

#[test]
fn access_rules_any_payer_delegates_commits_undelegates() {
    for c in &both() {
        let mut w = world_with_traders(c, 32, 3);
        let (t1, t2) = (w.who(1), w.who(2));
        w.place(&t1, 0, 99, 3).unwrap();
        w.place(&t2, 1, 101, 3).unwrap();
        // An unregistered stranger (not the authority) delegates.
        let stranger = w.outsider;
        w.delegate(&stranger);
        // ER: register/deposit stays authority-only.
        let s = w.outsider();
        let sp = s.pubkey();
        let tp = t1.pubkey();
        assert_eq!(w.register(&s, true, &s, &sp, 10, 10), Err(E::MissingRequiredSignature), "ER self-register by stranger");
        assert_eq!(w.register(&t1, true, &t1, &tp, 10, 10), Err(E::MissingRequiredSignature), "ER deposit by trader");
        let a = w.auth();
        assert_eq!(w.register(&a, false, &t2, &tp, 10, 10), Err(E::MissingRequiredSignature), "ER authority not signing");
        w.deposit(&tp, 10, 10).unwrap();
        // Trade on ER.
        w.place(&t1, 0, 101, 2).unwrap();
        assert_eq!(w.chain().total_trades, 1);
        // Commit by someone else entirely (the stranger), and a non-signing commit fails.
        let market = w.market;
        let t3 = w.who(3);
        w.reject("commit", &t3, vec![ix_commit(c, &s.pubkey(), false, &market, false)], &[], E::MissingRequiredSignature, "commit non-signer");
        w.reject("commit", &t3, vec![ix_commit(c, &s.pubkey(), false, &market, true)], &[], E::MissingRequiredSignature, "commit+undelegate non-signer");
        let mut bad = ix_commit(c, &t3.pubkey(), true, &market, false);
        bad.accounts[1].is_writable = false;
        w.reject("commit", &t3, vec![bad], &[], E::InvalidAccountData, "commit read-only market");
        let mut bad = ix_commit(c, &t3.pubkey(), true, &market, false);
        bad.accounts[1] = AccountMeta::new(t3.pubkey(), false);
        w.reject("commit", &t3, vec![bad], &[], E::InvalidAccountData, "commit market=payer dup");
        let mut bad = ix_commit(c, &t3.pubkey(), true, &market, false);
        bad.accounts[2] = AccountMeta::new_readonly(Address::new_unique(), false);
        w.reject("commit", &t3, vec![bad], &[], E::IncorrectProgramId, "commit wrong magic program");
        let mut bad = ix_commit(c, &t3.pubkey(), true, &market, false);
        bad.accounts[3] = AccountMeta::new(Address::new_unique(), false);
        w.reject("commit", &t3, vec![bad], &[], E::InvalidAccountData, "commit non-canonical magic context");
        w.commit(&s, false);
        w.settle(false);
        let t3 = w.who(3);
        w.place(&t3, 1, 99, 1).unwrap();
        // Commit + undelegate by a third, unrelated payer.
        w.commit(&t3, true);
        w.settle(true);
        assert_eq!(w.chain(), w.model);
        // Base again: trading and authority deposits work, non-authority deposits still fail.
        w.place(&t2, 0, 50, 1).unwrap();
        w.deposit(&tp, 1, 1).unwrap();
        assert_eq!(w.register(&s, true, &s, &sp, 1, 1), Err(E::MissingRequiredSignature));
        // Re-delegation by yet another payer (trader 2), then back again.
        let t2s = w.pool[2];
        w.delegate(&t2s);
        let t1 = w.who(1);
        w.cancel_as(&t1, true, 1).ok();
        let o = w.outsider();
        w.commit(&o, true);
        w.settle(true);
        assert_eq!(w.chain(), w.model);
    }
}

/// README "delegate": the payer funds the delegation record/metadata; on undelegation the delegation
/// program pays most of it to the fee vaults and refunds only the remainder to the payer.
/// Checked against the real delegation program (`fixtures/dlp.so`): where do the delegation record /
/// metadata lamports go when the market is undelegated?
#[test]
fn readme_claim_delegation_rent_goes_to_fee_vaults() {
    let c = cfg_default();
    let mut w = world_with_traders(&c, 33, 1);
    let delegator = w.outsider;
    let d = kp(&delegator).pubkey();
    let start = w.base.get_account(&d).unwrap().lamports;
    w.delegate(&delegator);
    let after_delegate = w.base.get_account(&d).unwrap().lamports;
    let rec = dlp_api::pda::delegation_record_pda_from_delegated_account(&w.market);
    let meta = dlp_api::pda::delegation_metadata_pda_from_delegated_account(&w.market);
    let lam = |s: &LiteSVM, k: &Address| s.get_account(k).map(|a| a.lamports).unwrap_or(0);
    let locked = lam(&w.base, &rec) + lam(&w.base, &meta);
    let fees = dlp_api::pda::fees_vault_pda();
    let vfees = dlp_api::pda::validator_fees_vault_pda_from_validator(&w.validator.pubkey());
    let (f0, v0) = (lam(&w.base, &fees), lam(&w.base, &vfees));
    let o = w.outsider();
    w.commit(&o, true);
    w.settle(true);
    let end = w.base.get_account(&d).unwrap().lamports;
    let (f1, v1) = (lam(&w.base, &fees), lam(&w.base, &vfees));
    println!(
        "delegator paid {} (fees + record/metadata rent {locked}); refunded on undelegation: {}; protocol fees vault +{}, validator fees vault +{}",
        start - after_delegate,
        end - after_delegate,
        f1 - f0,
        v1 - v0
    );
    let refund = end - after_delegate;
    assert!(refund <= locked, "payer refund {refund} exceeds the locked delegation rent {locked}");
    assert_eq!(refund + (f1 - f0) + (v1 - v0), locked, "delegation rent must be split between payer refund and fee vaults");
}

/// While delegated, nobody but the delegation program can recreate the market through the
/// undelegate callback (forged buffer signer, wrong seeds, fake buffer owner).
#[test]
fn forged_undelegate_callback_rejected() {
    for c in &both() {
        let mut w = world_with_traders(c, 35, 1);
        let delegator = w.outsider;
        w.delegate(&delegator);
        let market = w.market;
        let attacker = w.who(1);
        let seeds = vec![c.l.tag.to_vec(), w.model.authority.to_bytes().to_vec()];
        let ubuf = pda(&[b"undelegate-buffer", market.as_ref()], &DLP_ID).0;
        // A buffer that looks right but is attacker-owned, with attacker-chosen data.
        let mut evil = w.base.get_account(&market).unwrap().data;
        let off = c.l.tr(0, "quoteFree", "u64");
        evil[off..off + 8].copy_from_slice(&u64::MAX.to_le_bytes());
        for (buf_owner, s) in [
            (SYSTEM_ID, seeds.clone()),
            (attacker.pubkey(), seeds.clone()),
            (DLP_ID, vec![b"clob".to_vec(), Address::new_unique().to_bytes().to_vec()]),
            (DLP_ID, vec![seeds[0].clone()]),
        ] {
            w.base.set_account(ubuf, Account { lamports: LAMPORTS_PER_SOL, data: evil.clone(), owner: buf_owner, ..Default::default() }).unwrap();
            let ix = Instruction::new_with_bytes(
                c.pid,
                &oracle::callback_data(&s),
                vec![AccountMeta::new(market, false), AccountMeta::new(ubuf, true), AccountMeta::new(attacker.pubkey(), true), AccountMeta::new_readonly(SYSTEM_ID, false)],
            );
            let (res, _) = exec(&mut w.base, &attacker, &[ix], &[ubuf]);
            assert!(res.is_err(), "{}: forged callback (buffer owner {buf_owner}, {} seeds) accepted", c.name, s.len());
            let acc = w.base.get_account(&market).unwrap();
            assert_eq!(acc.owner, DLP_ID, "market still delegated");
        }
    }
}
