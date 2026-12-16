//! Golden wire vectors in `vectors/*.json`, produced from the Rust API crates
//! (`magicblock-delegation-program-api`, `magicblock-magic-program-api`).
//! `MagicSVM/Wire.lean` checks its pure encoders against the same files with `#guard`.
//!
//! Regenerate with `UPDATE_VECTORS=1 cargo test --test vectors`.

use magic_svm_test::*;
use serde_json::{json, Value};
use solana_address::Address;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn seed_sets() -> Vec<Vec<Vec<u8>>> {
    let s32 = (0u8..32).collect::<Vec<u8>>();
    vec![
        vec![b"counter".to_vec()],
        vec![vec![]],
        vec![b"counter".to_vec(), s32.clone()],
        vec![b"a".to_vec(), s32.clone(), b"xyz".to_vec()],
        vec![s32.clone(), s32.clone(), s32.clone(), s32],
    ]
}

fn delegate_vectors() -> Value {
    let validator = Address::from_str_const("MAS1Dt9qreoRMQ14YQuhg8UTZMMzDdKhmkZMECCzk57");
    let mut out = vec![];
    for seeds in seed_sets() {
        for (cfm, v) in [(u32::MAX, None), (0, Some(validator)), (30_000, None)] {
            out.push(json!({
                "commit_frequency_ms": cfm,
                "seeds": seeds.iter().map(|s| hex(s)).collect::<Vec<_>>(),
                "validator": v.map(|v: Address| hex(v.as_ref())),
                "data": hex(&oracle::delegate_data(cfm, &seeds, v)),
            }));
        }
    }
    Value::Array(out)
}

fn intent_vectors() -> Value {
    let mut out = vec![];
    for n in 1..=3u8 {
        for undelegate in [false, true] {
            out.push(json!({ "accounts": n, "undelegate": undelegate, "data": hex(&oracle::intent_data(n, undelegate)) }));
        }
    }
    Value::Array(out)
}

fn callback_vectors() -> Value {
    let sets = seed_sets().into_iter().filter(|s| s.len() <= 3);
    Value::Array(
        sets.map(|seeds| {
            json!({ "seeds": seeds.iter().map(|s| hex(s)).collect::<Vec<_>>(), "data": hex(&oracle::callback_data(&seeds)) })
        })
        .collect(),
    )
}

#[test]
fn golden_vectors_match_api_crates() {
    let update = std::env::var("UPDATE_VECTORS").is_ok();
    for (file, value) in [
        ("vectors/delegate.json", delegate_vectors()),
        ("vectors/intent_bundle.json", intent_vectors()),
        ("vectors/undelegate_callback.json", callback_vectors()),
    ] {
        let path = repo_path(file);
        let text = serde_json::to_string_pretty(&value).unwrap() + "\n";
        if update {
            std::fs::write(&path, &text).unwrap();
        } else {
            let committed = std::fs::read_to_string(&path).unwrap_or_default();
            assert_eq!(committed, text, "{file} is stale; run UPDATE_VECTORS=1 cargo test --test vectors");
        }
    }
}

/// Spot-check the hand-written layouts documented in `MagicSVM/Intent.lean` and
/// `MagicSVM/Delegate.lean` against the oracle.
#[test]
fn documented_layouts() {
    assert_eq!(
        oracle::intent_data(1, false),
        [&11u32.to_le_bytes()[..], &[1], &0u32.to_le_bytes(), &1u64.to_le_bytes(), &[2], &[0, 0, 0], &0u64.to_le_bytes()].concat()
    );
    assert_eq!(
        oracle::intent_data(2, true),
        [&11u32.to_le_bytes()[..], &[0, 1], &0u32.to_le_bytes(), &2u64.to_le_bytes(), &[2, 3], &0u32.to_le_bytes(), &[0, 0], &0u64.to_le_bytes()]
            .concat()
    );
    let d = oracle::delegate_data(u32::MAX, &[b"ab".to_vec()], None);
    assert_eq!(d, [&0u64.to_le_bytes()[..], &u32::MAX.to_le_bytes(), &1u32.to_le_bytes(), &2u32.to_le_bytes(), b"ab", &[0]].concat());
}
