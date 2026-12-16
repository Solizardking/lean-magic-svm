//! Randomized deposit / withdraw / transfer / donation sequences against the real SPL Token
//! program. A Rust mirror of the ledger predicts which instructions succeed; after every
//! instruction the on-chain ledger must equal the mirror and `vault.amount == Σ ledger + donations`
//! (checked by `Env::exec`).

use magic_svm_test::vault::{Env, NUM_SLOTS};
use magic_svm_test::*;
use solana_address::Address;
use solana_instruction::error::InstructionError as E;
use solana_keypair::Keypair;
use solana_signer::Signer;

/// xorshift64*: deterministic, no extra dependency.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// What the program should do with an op given the mirror ledger, or the expected error.
fn expect_err(slots: &[(Address, u64)], user: &Address, op: u8, from: usize, to: usize, amount: u64, wallet: u64) -> Option<E> {
    if amount == 0 || from >= NUM_SLOTS || (op == 3 && to >= NUM_SLOTS) {
        return Some(E::InvalidArgument);
    }
    if op == 3 && from == to {
        return Some(E::InvalidArgument);
    }
    let (owner, bal) = slots[from];
    match op {
        1 if owner != Address::default() && owner != *user => Some(E::MissingRequiredSignature),
        1 if amount > wallet => Some(E::Custom(1)), // SPL Token InsufficientFunds
        2 | 3 if owner != *user => Some(E::MissingRequiredSignature),
        3 if slots[to].0 == Address::default() => Some(E::InvalidArgument),
        2 | 3 if amount > bal => Some(E::InsufficientFunds),
        _ => None,
    }
}

fn run(seed: u64, steps: usize) {
    let mut rng = Rng(seed);
    let mut env = Env::new();
    let users: Vec<Keypair> = (0..5).map(|_| env.user(10_000)).collect();
    let mut mirror = env.read().slots;
    let mut ok_count = 0;
    for step in 0..steps {
        let u = &users[rng.below(users.len() as u64) as usize];
        let user = u.pubkey();
        // Mostly the user's own slots (else free ones), sometimes anyone's, occasionally out of range.
        let mut own: Vec<usize> = (0..NUM_SLOTS).filter(|&i| mirror[i].0 == user).collect();
        if own.is_empty() {
            own = (0..NUM_SLOTS).filter(|&i| mirror[i].0 == Address::default()).collect();
        }
        let pick = |rng: &mut Rng| match rng.below(10) {
            0 => NUM_SLOTS + rng.below(3) as usize,
            1..=3 => rng.below(NUM_SLOTS as u64) as usize,
            _ if !own.is_empty() => own[rng.below(own.len() as u64) as usize],
            _ => rng.below(NUM_SLOTS as u64) as usize,
        };
        let from = pick(&mut rng);
        let to = pick(&mut rng);
        let op = [1u8, 1, 2, 3, 3, 0][rng.below(6) as usize];
        if op == 0 {
            env.donate(1 + rng.below(50));
            continue;
        }
        let wallet = magic_svm_test::token::amount(&env.svm, &env.ata(&user));
        // Amounts around what can succeed: the wallet for deposits, the slot balance otherwise.
        let limit = if op == 1 { wallet } else { mirror.get(from).map_or(0, |s| s.1) };
        let amount = match rng.below(8) {
            0 => 0,
            1 => limit + 1 + rng.below(5),
            2 => limit,
            _ => 1 + rng.below(limit.clamp(1, 600)),
        };
        let want = expect_err(&mirror, &user, op, from, to, amount, wallet);
        let res = match op {
            1 => env.deposit(u, from as u8, amount),
            2 => env.withdraw(u, from as u8, amount),
            _ => env.transfer(u, from as u8, to as u8, amount),
        };
        match want {
            Some(e) => assert_eq!(ix_err(res), e, "seed {seed} step {step}: op {op} from {from} to {to} amount {amount}"),
            None => {
                ok(res);
                ok_count += 1;
                match op {
                    1 => {
                        mirror[from].0 = user;
                        mirror[from].1 += amount;
                    }
                    2 => mirror[from].1 -= amount,
                    _ => {
                        mirror[from].1 -= amount;
                        mirror[to].1 += amount;
                    }
                }
            }
        }
        assert_eq!(env.read().slots, mirror, "seed {seed} step {step}: ledger matches the mirror");
    }
    assert!(ok_count > steps / 5, "seed {seed}: only {ok_count} successful ops");

    // Drain: every owner withdraws its balance; only donations stay in the vault.
    for (i, &(owner, bal)) in mirror.iter().enumerate() {
        if bal > 0 {
            let kp = users.iter().find(|k| k.pubkey() == owner).unwrap();
            ok(env.withdraw(kp, i as u8, bal));
        }
    }
    assert_eq!(env.read().total(), 0);
    assert_eq!(env.vault_amount(), env.donated);
}

#[test]
fn random_sequences_keep_vault_equal_to_ledger() {
    for seed in [1, 0xDEAD_BEEF, 42, 7_777_777] {
        run(seed, 250);
    }
}
