//! `MagicExamples.Vault` (`build/vault.so`): instruction builders, a state decoder and [`Env`], a
//! base-layer fixture with a real SPL Token mint and vault that checks the custody invariant
//! (`vault.amount == Σ ledger + donations`) after every instruction it sends.

use super::token::{self, TOKEN_ID};
use super::*;

/// Program id the vault example is deployed at in tests.
pub const PROGRAM_ID: Address = Address::new_from_array([0xB7; 32]);
pub const SO: &str = "build/vault.so";
pub const STATE_SIZE: usize = 744;
pub const NUM_SLOTS: usize = 16;
pub const DECIMALS: u8 = 6;

/// The state of the vault for `mint` run by ER `validator`: `["state", mint, validator]`.
pub fn state_address(mint: &Address, validator: &Address) -> (Address, u8) {
    pda(&[b"state", mint.as_ref(), validator.as_ref()], &PROGRAM_ID)
}

pub fn authority(state: &Address) -> (Address, u8) {
    pda(&[b"auth", state.as_ref()], &PROGRAM_ID)
}

/// Op 0: `[0, validator]`.
pub fn init(payer: &Address, mint: &Address, vault: &Address, validator: &Address) -> Instruction {
    let mut data = vec![0];
    data.extend(validator.to_bytes());
    Instruction::new_with_bytes(
        PROGRAM_ID,
        &data,
        vec![
            AccountMeta::new(*payer, true),
            AccountMeta::new(state_address(mint, validator).0, false),
            AccountMeta::new_readonly(*mint, false),
            AccountMeta::new_readonly(*vault, false),
            AccountMeta::new_readonly(SYSTEM_ID, false),
        ],
    )
}

fn amount_data(op: u8, slot: u8, amount: u64) -> Vec<u8> {
    let mut data = vec![op, slot];
    data.extend(amount.to_le_bytes());
    data
}

/// Op 1: `amount` from `src` (owned by or delegated to `user`) into slot `slot`.
pub fn deposit(user: &Address, state: &Address, mint: &Address, vault: &Address, src: &Address, slot: u8, amount: u64) -> Instruction {
    Instruction::new_with_bytes(
        PROGRAM_ID,
        &amount_data(1, slot, amount),
        vec![
            AccountMeta::new_readonly(*user, true),
            AccountMeta::new(*state, false),
            AccountMeta::new(*src, false),
            AccountMeta::new(*vault, false),
            AccountMeta::new_readonly(*mint, false),
            AccountMeta::new_readonly(TOKEN_ID, false),
        ],
    )
}

/// Op 2: `amount` from slot `slot` to the token account `dst`.
pub fn withdraw(user: &Address, state: &Address, mint: &Address, vault: &Address, dst: &Address, slot: u8, amount: u64) -> Instruction {
    Instruction::new_with_bytes(
        PROGRAM_ID,
        &amount_data(2, slot, amount),
        vec![
            AccountMeta::new_readonly(*user, true),
            AccountMeta::new(*state, false),
            AccountMeta::new(*dst, false),
            AccountMeta::new(*vault, false),
            AccountMeta::new_readonly(*mint, false),
            AccountMeta::new_readonly(TOKEN_ID, false),
            AccountMeta::new_readonly(authority(state).0, false),
        ],
    )
}

/// Op 3: ledger-only move from slot `from` (the user's) to slot `to`.
pub fn transfer(user: &Address, state: &Address, from: u8, to: u8, amount: u64) -> Instruction {
    let mut data = vec![3, from, to];
    data.extend(amount.to_le_bytes());
    Instruction::new_with_bytes(PROGRAM_ID, &data, vec![AccountMeta::new_readonly(*user, true), AccountMeta::new(*state, false)])
}

/// Op 4: `[4, commit_frequency_ms]`; always delegates to the validator stored at Init.
pub fn delegate(payer: &Address, state: &Address, commit_frequency_ms: u32) -> Instruction {
    let mut data = vec![4];
    data.extend(commit_frequency_ms.to_le_bytes());
    let mut accounts = counter::delegate_accounts(payer, state);
    accounts[2] = AccountMeta::new_readonly(PROGRAM_ID, false);
    accounts[3] = AccountMeta::new(pda(&[b"buffer", state.as_ref()], &PROGRAM_ID).0, false);
    Instruction::new_with_bytes(PROGRAM_ID, &data, accounts)
}

/// Op 5 (commit) or 6 (commit + undelegate).
pub fn commit(payer: &Address, state: &Address, undelegate: bool) -> Instruction {
    Instruction::new_with_bytes(
        PROGRAM_ID,
        &[if undelegate { 6 } else { 5 }],
        vec![
            AccountMeta::new(*payer, true),
            AccountMeta::new_readonly(MAGIC_ID, false),
            AccountMeta::new(MAGIC_CONTEXT_ID, false),
            AccountMeta::new(*state, false),
        ],
    )
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    pub bump: u8,
    pub auth_bump: u8,
    pub decimals: u8,
    pub mint: Address,
    pub vault: Address,
    pub validator: Address,
    /// `(owner, balance)`; a free slot has the default (all-zero) owner.
    pub slots: Vec<(Address, u64)>,
}

impl State {
    pub fn decode(data: &[u8]) -> State {
        assert_eq!(data.len(), STATE_SIZE);
        let key = |o: usize| Address::try_from(&data[o..o + 32]).unwrap();
        let slots = (0..NUM_SLOTS)
            .map(|i| {
                let o = 72 + 40 * i;
                (key(o), u64::from_le_bytes(data[o + 32..o + 40].try_into().unwrap()))
            })
            .collect();
        State { bump: data[0], auth_bump: data[1], decimals: data[2], mint: key(8), vault: key(40), validator: key(712), slots }
    }

    pub fn total(&self) -> u64 {
        self.slots.iter().map(|s| s.1).sum()
    }
}

/// Base layer with the vault program, a mint, its vault, a registered ER validator and a state
/// initialized with that validator.
pub struct Env {
    pub svm: LiteSVM,
    /// Mint authority and payer for fixtures.
    pub minter: Keypair,
    pub mint: Address,
    pub vault: Address,
    pub state: Address,
    /// The validator stored in the state (the only one it can be delegated to).
    pub validator: Validator,
    /// Tokens sent straight to the vault (owed to nobody).
    pub donated: u64,
}

impl Env {
    pub fn new() -> Env {
        let mut svm = base_layer_for(&PROGRAM_ID, SO);
        let minter = funded(&mut svm);
        let mint = Keypair::new();
        token::create_mint(&mut svm, &minter, &mint, &minter.pubkey(), DECIMALS, &TOKEN_ID);
        let mint = mint.pubkey();
        let validator = Validator::new(&mut svm);
        let state = state_address(&mint, &validator.pubkey()).0;
        let vault = Keypair::new();
        token::create_account(&mut svm, &minter, &vault, &mint, &authority(&state).0, &TOKEN_ID);
        let vault = vault.pubkey();
        ok(send(&mut svm, &minter, &[init(&minter.pubkey(), &mint, &vault, &validator.pubkey())], &[]));
        let env = Env { svm, minter, mint, vault, state, validator, donated: 0 };
        env.check();
        env
    }

    /// A funded wallet with an ATA holding `tokens`.
    pub fn user(&mut self, tokens: u64) -> Keypair {
        let kp = funded(&mut self.svm);
        let ata = token::create_ata(&mut self.svm, &self.minter, &kp.pubkey(), &self.mint);
        if tokens > 0 {
            token::mint_to(&mut self.svm, &self.minter, &self.mint, &ata, tokens);
        }
        kp
    }

    pub fn ata(&self, owner: &Address) -> Address {
        token::ata(owner, &self.mint)
    }

    pub fn read(&self) -> State {
        State::decode(&self.svm.get_account(&self.state).expect("state").data)
    }

    pub fn vault_amount(&self) -> u64 {
        token::amount(&self.svm, &self.vault)
    }

    /// The custody invariant, while the state is on the base layer and owned by the program.
    pub fn check(&self) {
        let acc = self.svm.get_account(&self.state).expect("state");
        if acc.owner == PROGRAM_ID {
            assert_eq!(self.vault_amount(), self.read().total() + self.donated, "vault.amount == Σ ledger + donations");
        }
    }

    /// Send `ix` paid by `payer`. A failed instruction must leave the state and vault untouched;
    /// either way the invariant must hold afterwards.
    pub fn exec(&mut self, payer: &Keypair, ix: Instruction) -> TxResult {
        let before = (self.svm.get_account(&self.state), self.svm.get_account(&self.vault));
        let res = send(&mut self.svm, payer, &[ix], &[]);
        if res.is_err() {
            assert_eq!((self.svm.get_account(&self.state), self.svm.get_account(&self.vault)), before, "failed ix changed state");
        }
        self.check();
        res
    }

    pub fn deposit_ix(&self, user: &Address, slot: u8, amount: u64) -> Instruction {
        deposit(user, &self.state, &self.mint, &self.vault, &self.ata(user), slot, amount)
    }

    pub fn withdraw_ix(&self, user: &Address, slot: u8, amount: u64) -> Instruction {
        withdraw(user, &self.state, &self.mint, &self.vault, &self.ata(user), slot, amount)
    }

    pub fn deposit(&mut self, user: &Keypair, slot: u8, amount: u64) -> TxResult {
        let ix = self.deposit_ix(&user.pubkey(), slot, amount);
        self.exec(user, ix)
    }

    pub fn withdraw(&mut self, user: &Keypair, slot: u8, amount: u64) -> TxResult {
        let ix = self.withdraw_ix(&user.pubkey(), slot, amount);
        self.exec(user, ix)
    }

    pub fn transfer(&mut self, user: &Keypair, from: u8, to: u8, amount: u64) -> TxResult {
        let ix = transfer(&user.pubkey(), &self.state, from, to, amount);
        self.exec(user, ix)
    }

    /// Mint `amount` straight into the vault.
    pub fn donate(&mut self, amount: u64) {
        let (mint, vault) = (self.mint, self.vault);
        token::mint_to(&mut self.svm, &self.minter, &mint, &vault, amount);
        self.donated += amount;
        self.check();
    }

    /// An ER simulation holding a clone of the (delegated) state.
    pub fn to_er(&self) -> LiteSVM {
        let mut er = er_layer_for(&PROGRAM_ID, SO);
        clone_account(&self.svm, &mut er, &self.state, &PROGRAM_ID);
        er
    }
}

impl Default for Env {
    fn default() -> Self {
        Env::new()
    }
}
