//! Compute units of every Counter and Vault instruction, printed as a Markdown table:
//! `cargo test --manifest-path harness/Cargo.toml --test cu_report -- --nocapture`.
//! Each number is the whole top-level instruction, CPIs included (delegation program, System,
//! SPL Token). ER rows run against the mock Magic program (a 150 CU builtin), so the real
//! Magic program costs more. The undelegate callback row is the program's own share of the
//! delegation program's `Undelegate` (from the runtime's `consumed` log line).

use dlp_api::instruction_builder as dlp;
use litesvm::LiteSVM;
use magic_svm_test::token;
use magic_svm_test::vault::{self, Env, PROGRAM_ID};
use magic_svm_test::*;
use solana_address::Address;
use solana_signer::Signer;

/// Compute units the runtime logged for the outermost invocation of `program` in `meta`.
fn program_cu(meta: &litesvm::types::TransactionMetadata, program: &Address) -> u64 {
    let prefix = format!("Program {program} consumed ");
    let line = meta.logs.iter().find(|l| l.starts_with(&prefix)).expect("consumed log line");
    line[prefix.len()..].split(' ').next().unwrap().parse().unwrap()
}

/// Settle `account` like the validator, with `Undelegate` in its own transaction; returns the
/// owner program's callback CUs.
fn undelegate(base: &mut LiteSVM, v: &Validator, account: &Address, owner: &Address, er_data: Vec<u8>, lamports: u64, rent_payer: &Address) -> u64 {
    let id = v.pubkey();
    let args = dlp_api::args::CommitStateArgs { nonce: 1, lamports, allow_undelegation: true, data: er_data };
    ok(send(base, &v.identity, &[dlp::commit_state(id, *account, *owner, args), dlp::finalize(id, *account)], &[]));
    let meta = ok(send(base, &v.identity, &[dlp::undelegate(id, *account, *owner, *rent_payer)], &[]));
    program_cu(&meta, owner)
}

#[test]
fn print_cu_table() {
    let mut rows: Vec<(&str, &str, &str, u64)> = vec![];

    // Counter (2 seeds), as in tests/lifecycle.rs.
    let mut base = base_layer();
    let validator = Validator::new(&mut base);
    let payer = funded(&mut base);
    let seeds = vec![b"counter".to_vec(), vec![7u8; 32]];
    let (c, _) = counter::address(&seeds);
    let cu = |m: litesvm::types::TransactionMetadata| m.compute_units_consumed;
    rows.push(("Counter", "Init (2 seeds)", "base", cu(ok(send(&mut base, &payer, &[counter::init(&payer.pubkey(), &seeds)], &[])))));
    rows.push(("Counter", "Increment", "base", cu(ok(send(&mut base, &payer, &[counter::increment(&c)], &[])))));
    let ix = counter::delegate(&payer.pubkey(), &c, u32::MAX, Some(validator.pubkey()));
    rows.push(("Counter", "Delegate (2 seeds)", "base", cu(ok(send(&mut base, &payer, &[ix], &[])))));
    let mut er = er_layer();
    clone_account(&base, &mut er, &c, &COUNTER_ID);
    let er_payer = funded(&mut er);
    rows.push(("Counter", "Increment", "ER", cu(ok(send(&mut er, &er_payer, &[counter::increment(&c)], &[])))));
    rows.push(("Counter", "Commit (1 account)", "ER", cu(ok(send(&mut er, &er_payer, &[counter::commit(&er_payer.pubkey(), &[c], false)], &[])))));
    rows.push(("Counter", "CommitAndUndelegate (1 account)", "ER", cu(ok(send(&mut er, &er_payer, &[counter::commit(&er_payer.pubkey(), &[c], true)], &[])))));
    let acc = er.get_account(&c).unwrap();
    rows.push(("Counter", "Undelegate callback (2 seeds)", "base", undelegate(&mut base, &validator, &c, &COUNTER_ID, acc.data, acc.lamports, &payer.pubkey())));

    // Vault.
    let mut env = Env::new();
    let state = env.state;
    // Init a second vault for the same mint under another validator, to measure Init.
    let other = Address::new_unique();
    let state2 = vault::state_address(&env.mint, &other).0;
    let vault2 = solana_keypair::Keypair::new();
    token::create_account(&mut env.svm, &env.minter, &vault2, &env.mint, &vault::authority(&state2).0, &token::TOKEN_ID);
    let ix = vault::init(&env.minter.pubkey(), &env.mint, &vault2.pubkey(), &other);
    rows.push(("Vault", "Init", "base", cu(ok(send(&mut env.svm, &env.minter, &[ix], &[])))));

    let alice = env.user(1_000);
    let bob = env.user(1_000);
    rows.push(("Vault", "Deposit (claims a slot)", "base", cu(ok(env.deposit(&alice, 0, 600)))));
    rows.push(("Vault", "Deposit (own slot)", "base", cu(ok(env.deposit(&alice, 0, 100)))));
    ok(env.deposit(&bob, 1, 500));
    rows.push(("Vault", "Withdraw", "base", cu(ok(env.withdraw(&alice, 0, 50)))));
    rows.push(("Vault", "Transfer", "base", cu(ok(env.transfer(&alice, 0, 1, 50)))));
    let ix = vault::delegate(&alice.pubkey(), &state, u32::MAX);
    rows.push(("Vault", "Delegate (3 seeds)", "base", cu(ok(env.exec(&alice, ix)))));
    let mut er = env.to_er();
    er.airdrop(&alice.pubkey(), LAMPORTS_PER_SOL).unwrap();
    let ix = vault::transfer(&alice.pubkey(), &state, 0, 1, 10);
    rows.push(("Vault", "Transfer", "ER", cu(ok(send_er(&mut er, &alice, &[ix], &[state])))));
    rows.push(("Vault", "Commit", "ER", cu(ok(send(&mut er, &alice, &[vault::commit(&alice.pubkey(), &state, false)], &[])))));
    rows.push(("Vault", "CommitAndUndelegate", "ER", cu(ok(send(&mut er, &alice, &[vault::commit(&alice.pubkey(), &state, true)], &[])))));
    let acc = er.get_account(&state).unwrap();
    rows.push(("Vault", "Undelegate callback (3 seeds)", "base", undelegate(&mut env.svm, &env.validator, &state, &PROGRAM_ID, acc.data, acc.lamports, &alice.pubkey())));
    env.check();

    println!("\n| Program | Instruction | Layer | CU |\n|---|---|---|---:|");
    for (program, name, layer, units) in &rows {
        println!("| {program} | {name} | {layer} | {units} |");
        assert!(*units > 0 && *units < 200_000, "{program} {name}: {units} CU");
    }
    for so in ["build/counter.so", "build/vault.so"] {
        println!("{so}: {} bytes", program_bytes(so).len());
    }
}
