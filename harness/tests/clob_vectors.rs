//! CLOB client vectors for the TS lane:
//! - `vectors/clob_layout_{default,large}.json` (emitted by `lake exe magic-layout`) agree with
//!   the harness decoder's layout;
//! - `vectors/clob_snapshots_{default,large}.json`: raw market bytes from a deterministic harness
//!   run plus the harness's decoded JSON, which the TS decoder must reproduce exactly;
//! - `vectors/clob_instructions.json`: every instruction (data + account metas) from the
//!   harness builders, which the TS encoders must reproduce exactly.
//!
//! Regenerate with `UPDATE_VECTORS=1 cargo test --test clob_vectors`.

use magic_svm_test::clob::{Book, Config, ASK, BASE, BID, CONFIGS, HEADER_SIZE, ORDER_STRIDE, QUOTE, TRADER_STRIDE, VAULT_TAG};
use magic_svm_test::*;
use serde_json::{json, Value};
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn offsets(section: &Value) -> Vec<(String, u64, String)> {
    section["fields"]
        .as_array()
        .unwrap()
        .iter()
        .map(|f| (f["name"].as_str().unwrap().into(), f["offset"].as_u64().unwrap(), f["type"].as_str().unwrap().into()))
        .collect()
}

#[test]
fn layout_json_matches_decoder() {
    for cfg in CONFIGS {
        let text = std::fs::read_to_string(repo_path(&format!("vectors/clob_layout_{}.json", cfg.name))).unwrap();
        let l: Value = serde_json::from_str(&text).unwrap();
        assert_eq!(l["schema"], "magic-clob-layout/v2");
        assert_eq!(l["maxTraders"], cfg.max_traders);
        assert_eq!(l["maxOrders"], cfg.max_orders);
        assert_eq!(l["maxOrdersPerTrader"], cfg.max_orders_per_trader);
        assert_eq!(l["tag"], hex(&cfg.tag));
        assert_eq!(l["seeds"], json!(["tag", "authority"]));
        assert_eq!(l["vaultTag"], hex(&VAULT_TAG));
        assert_eq!(l["vaultSeeds"], json!(["vaultTag", "market"]));
        assert_eq!(l["marketSize"], cfg.market_size());
        assert_eq!(l["header"]["size"], HEADER_SIZE);
        assert_eq!((l["trader"]["base"].clone(), l["trader"]["stride"].clone(), l["trader"]["count"].clone()),
            (json!(HEADER_SIZE), json!(TRADER_STRIDE), json!(cfg.max_traders)));
        assert_eq!((l["order"]["base"].clone(), l["order"]["stride"].clone(), l["order"]["count"].clone()),
            (json!(cfg.order_base()), json!(ORDER_STRIDE), json!(cfg.max_orders)));
        let s = |v: &[(&str, u64, &str)]| v.iter().map(|(n, o, t)| (n.to_string(), *o, t.to_string())).collect::<Vec<_>>();
        assert_eq!(offsets(&l["header"]), s(&[
            ("initialized", 0, "u8"), ("bump", 1, "u8"), ("vaultBump", 2, "u8"), ("baseDecimals", 3, "u8"),
            ("quoteDecimals", 4, "u8"), ("authority", 8, "pubkey"), ("nextOrderId", 40, "u64"),
            ("numTraders", 48, "u64"), ("totalTrades", 56, "u64"), ("totalBaseVol", 64, "u64"),
            ("totalQuoteVol", 72, "u64"), ("lastPrice", 80, "u64"), ("lastQty", 88, "u64"),
            ("lastSide", 96, "u8"), ("seq", 104, "u64"), ("baseMint", 128, "pubkey"), ("quoteMint", 160, "pubkey"),
            ("baseVault", 192, "pubkey"), ("quoteVault", 224, "pubkey"),
        ]));
        assert_eq!(offsets(&l["trader"]), s(&[
            ("owner", 0, "pubkey"), ("baseFree", 32, "u64"), ("baseLocked", 40, "u64"),
            ("quoteFree", 48, "u64"), ("quoteLocked", 56, "u64"),
        ]));
        assert_eq!(offsets(&l["order"]), s(&[
            ("active", 0, "u8"), ("side", 1, "u8"), ("traderIdx", 2, "u8"), ("orderId", 8, "u64"),
            ("price", 16, "u64"), ("remaining", 24, "u64"), ("origQty", 32, "u64"),
        ]));
    }
}

/// Deterministic scenario; returns `(label, market bytes)` at a few points.
fn scenario(cfg: Config) -> Vec<(&'static str, Vec<u8>)> {
    let mut b = Book::new(cfg, Keypair::new_from_array([0xA0; 32]));
    let raw = |b: &Book| b.svm.get_account(&b.market).unwrap().data;
    let mut out = vec![("initialized", raw(&b))];
    let alice = b.trader(1, 1_000, 50_000);
    let bob = b.trader(2, 500, 80_000);
    let carol = b.trader(3, 100, u64::MAX / 2);
    out.push(("registered", raw(&b)));
    ok(b.place(&alice, ASK, 105, 10));
    ok(b.place(&alice, ASK, 101, 7));
    ok(b.place(&bob, BID, 99, 20));
    ok(b.place(&bob, ASK, 110, 3));
    out.push(("resting", raw(&b)));
    ok(b.place(&carol, BID, 106, 12)); // fills 7 @101 (id 2), then 5 @105 (id 1)
    ok(b.place(&carol, ASK, 99, 4)); // fills 4 @99 (id 3)
    ok(b.cancel(&bob, 4));
    ok(b.place(&alice, BID, 106, 2)); // STP cancels alice's own ask @105; rests as id 5
    out.push(("traded", raw(&b)));
    ok(b.withdraw(&carol, BASE, 10));
    ok(b.withdraw(&bob, QUOTE, 1_000));
    out.push(("withdrawn", raw(&b)));
    out
}

fn check_or_update(file: &str, value: Value) {
    let text = serde_json::to_string_pretty(&value).unwrap() + "\n";
    let path = repo_path(file);
    if std::env::var("UPDATE_VECTORS").is_ok() {
        std::fs::write(&path, &text).unwrap();
    } else {
        let committed = std::fs::read_to_string(&path).unwrap_or_default();
        assert_eq!(committed, text, "{file} is stale; run UPDATE_VECTORS=1 cargo test --test clob_vectors");
    }
}

#[test]
fn market_snapshots() {
    for cfg in CONFIGS {
        let snaps: Vec<Value> = scenario(cfg)
            .into_iter()
            .map(|(label, data)| json!({ "label": label, "data": hex(&data), "decoded": cfg.decode(&data).to_json() }))
            .collect();
        check_or_update(
            &format!("vectors/clob_snapshots_{}.json", cfg.name),
            json!({ "config": cfg.name, "programId": cfg.program_id.to_string(), "snapshots": snaps }),
        );
    }
}

fn ix_json(name: &str, args: Value, ix: &Instruction) -> Value {
    json!({
        "name": name,
        "args": args,
        "data": hex(&ix.data),
        "accounts": ix.accounts.iter().map(|m| json!({
            "pubkey": m.pubkey.to_string(), "isSigner": m.is_signer, "isWritable": m.is_writable,
        })).collect::<Vec<_>>(),
    })
}

#[test]
fn instruction_vectors() {
    let authority = Keypair::new_from_array([0xA0; 32]).pubkey();
    let trader = Keypair::new_from_array([1; 32]).pubkey();
    let validator = Address::from_str_const("MAS1Dt9qreoRMQ14YQuhg8UTZMMzDdKhmkZMECCzk57");
    let mints = [Address::new_from_array([0xB0; 32]), Address::new_from_array([0xB1; 32])];
    let vaults = [Address::new_from_array([0xB2; 32]), Address::new_from_array([0xB3; 32])];
    let user_tokens = [Address::new_from_array([0xD0; 32]), Address::new_from_array([0xD1; 32])];
    let out: Vec<Value> = CONFIGS
        .iter()
        .map(|cfg| {
            let (market, bump) = cfg.market(&authority);
            let (a, m, t) = (authority.to_string(), market.to_string(), trader.to_string());
            let s = |k: &Address| k.to_string();
            let big = u64::MAX - 1;
            let transfer_args = |asset: u8, amount: String, token: &str| {
                let i = asset as usize;
                json!({ "trader": t, "market": m, token: s(&user_tokens[i]), "vault": s(&vaults[i]),
                        "mint": s(&mints[i]), "asset": asset, "amount": amount })
            };
            let ixs = vec![
                ix_json("initMarket", json!({ "payer": a, "bump": bump, "baseMint": s(&mints[0]), "quoteMint": s(&mints[1]),
                        "baseVault": s(&vaults[0]), "quoteVault": s(&vaults[1]) }),
                    &cfg.init(&authority, mints, vaults)),
                ix_json("deposit", transfer_args(BASE, "1000".into(), "source"),
                    &cfg.deposit(&trader, &market, &user_tokens[0], &vaults[0], &mints[0], BASE, 1000)),
                ix_json("deposit", transfer_args(QUOTE, big.to_string(), "source"),
                    &cfg.deposit(&trader, &market, &user_tokens[1], &vaults[1], &mints[1], QUOTE, big)),
                ix_json("withdraw", transfer_args(BASE, "7".into(), "destination"),
                    &cfg.withdraw(&trader, &market, &user_tokens[0], &vaults[0], &mints[0], BASE, 7)),
                ix_json("withdraw", transfer_args(QUOTE, big.to_string(), "destination"),
                    &cfg.withdraw(&trader, &market, &user_tokens[1], &vaults[1], &mints[1], QUOTE, big)),
                ix_json("placeOrder", json!({ "trader": t, "market": m, "side": BID, "price": "101", "qty": big.to_string() }),
                    &cfg.place(&trader, &market, BID, 101, big)),
                ix_json("placeOrder", json!({ "trader": t, "market": m, "side": ASK, "price": "258", "qty": "7" }),
                    &cfg.place(&trader, &market, ASK, 258, 7)),
                ix_json("cancelOrder", json!({ "trader": t, "market": m, "orderId": "513" }), &cfg.cancel(&trader, &market, 513)),
                ix_json("delegate", json!({ "payer": t, "market": m, "validator": null }), &cfg.delegate(&trader, &market, None)),
                ix_json("delegate", json!({ "payer": t, "market": m, "validator": validator.to_string() }),
                    &cfg.delegate(&trader, &market, Some(validator))),
                ix_json("commit", json!({ "payer": t, "market": m }), &cfg.commit(&trader, &market, false)),
                ix_json("commitAndUndelegate", json!({ "payer": t, "market": m }), &cfg.commit(&trader, &market, true)),
            ];
            json!({ "config": cfg.name, "programId": cfg.program_id.to_string(), "instructions": ixs })
        })
        .collect();
    check_or_update("vectors/clob_instructions.json", Value::Array(out));
}

#[test]
fn decoder_clamps_corrupt_trader_count() {
    for cfg in CONFIGS {
        let mut data = vec![0u8; cfg.market_size()];
        data[48..56].copy_from_slice(&u64::MAX.to_le_bytes());
        let m = cfg.decode(&data);
        assert_eq!(m.traders.len(), cfg.max_traders);
        assert!(m.orders.is_empty());
    }
}
