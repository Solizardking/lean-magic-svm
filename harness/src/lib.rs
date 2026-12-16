//! `magic-svm-test`: LiteSVM harness for programs built with `MagicSVM` (lean-magic-svm).
//!
//! - [`base_layer`]: a LiteSVM with the real delegation program (`fixtures/dlp.so`, dumped
//!   from devnet) and the program under test.
//! - [`er_layer`]: an "ephemeral rollup" LiteSVM with the program under test and a mock Magic
//!   program (a builtin at `Magic1111…`) that records every `ScheduleIntentBundle` CPI; take
//!   them with [`take_intents`]. Delegated accounts are copied in with [`clone_account`].
//! - [`Validator`]: plays the ER validator on the base layer with the real delegation program
//!   (`CommitState` + `Finalize` + `Undelegate`, which CPIs the program's undelegate callback).
//! - [`counter`]: instruction builders for `MagicExamples.Counter` (`build/counter.so`).
//! - [`vault`]: builders, state decoder and an invariant-checking fixture for
//!   `MagicExamples.Vault` (`build/vault.so`) over a real SPL Token mint and vault.
//! - [`token`]: mints, token accounts and transfers on the real SPL Token program LiteSVM ships.
//! - [`send_er`]: [`send`] plus the ER's rule that only delegated accounts are writable.
//! - [`oracle`]: reference encodings built from the Rust API crates
//!   (`magicblock-delegation-program-api`, `magicblock-magic-program-api`).

use std::cell::RefCell;
use std::path::PathBuf;

use litesvm::types::{FailedTransactionMetadata, TransactionMetadata};
use solana_transaction_error::TransactionError;
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::error::InstructionError;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_program_runtime::declare_process_instruction;
use solana_program_runtime::solana_sbpf::program::BuiltinFunctionDefinition;
use solana_signer::Signer;
use solana_transaction::Transaction;

pub mod token;
pub mod vault;

pub use dlp_api;
pub use magicblock_magic_program_api as magic_api;

pub const DLP_ID: Address = Address::from_str_const("DELeGGvXpWV2fqJUhqcF5ZSYMS4JTLjteaAMARRSaeSh");
pub const MAGIC_ID: Address = Address::from_str_const("Magic11111111111111111111111111111111111111");
pub const MAGIC_CONTEXT_ID: Address =
    Address::from_str_const("MagicContext1111111111111111111111111111111");
pub const SYSTEM_ID: Address = Address::from_str_const("11111111111111111111111111111111");
/// Program id the counter example is deployed at in tests.
pub const COUNTER_ID: Address = Address::from_str_const("CounTer1111111111111111111111111111111111111");
/// `EXTERNAL_UNDELEGATE_DISCRIMINATOR` of the delegation program's callback.
pub const UNDELEGATE_DISC: [u8; 8] = [196, 28, 41, 206, 48, 37, 51, 167];
pub const LAMPORTS_PER_SOL: u64 = 1_000_000_000;

pub type TxResult = Result<TransactionMetadata, FailedTransactionMetadata>;

pub fn repo_path(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..").join(rel)
}

/// Bytes of a compiled program under the repo root (e.g. `build/counter.so`).
pub fn program_bytes(rel: &str) -> Vec<u8> {
    let path = repo_path(rel);
    std::fs::read(&path).unwrap_or_else(|e| {
        panic!(
            "{}: {e}. Build it first, e.g. lake exe magic-build MagicExamples.Counter \
             MagicExamples.Counter.entrypoint build/counter.so (see README)",
            path.display()
        )
    })
}

pub fn pda(seeds: &[&[u8]], program: &Address) -> (Address, u8) {
    Address::find_program_address(seeds, program)
}

/// Base layer: real delegation program + the counter program.
pub fn base_layer() -> LiteSVM {
    base_layer_for(&COUNTER_ID, "build/counter.so")
}

/// Base layer: real delegation program + the program at `program_so` (relative to this
/// repository) as `program_id`.
pub fn base_layer_for(program_id: &Address, program_so: &str) -> LiteSVM {
    base_layer_with(program_id, &program_bytes(program_so))
}

/// Base layer: real delegation program + `program` (ELF bytes, e.g. your own `build/*.so`) as
/// `program_id`. Use this from other repositories.
pub fn base_layer_with(program_id: &Address, program: &[u8]) -> LiteSVM {
    let mut svm = LiteSVM::new().with_sigverify(false);
    svm.add_program(DLP_ID, include_bytes!("../fixtures/dlp.so")).unwrap();
    svm.add_program(*program_id, program).unwrap();
    // Protocol fees vault the delegation program pays undelegation fees into.
    let fees_vault = dlp_api::pda::fees_vault_pda();
    let rent = svm.minimum_balance_for_rent_exemption(0);
    svm.set_account(fees_vault, Account { lamports: rent, owner: DLP_ID, ..Default::default() })
        .unwrap();
    svm
}

/// ER simulation: the counter program + mock Magic program + Magic context account.
pub fn er_layer() -> LiteSVM {
    er_layer_for(&COUNTER_ID, "build/counter.so")
}

/// ER simulation: the program at `program_so` (relative to this repository) + mock Magic
/// program + Magic context account.
pub fn er_layer_for(program_id: &Address, program_so: &str) -> LiteSVM {
    er_layer_with(program_id, &program_bytes(program_so))
}

/// ER simulation: `program` (ELF bytes) as `program_id` + mock Magic program + Magic context.
pub fn er_layer_with(program_id: &Address, program: &[u8]) -> LiteSVM {
    let mut svm = LiteSVM::new().with_sigverify(false);
    svm.add_program(*program_id, program).unwrap();
    svm.add_builtin(MAGIC_ID, MockMagic::register);
    svm.set_account(
        MAGIC_CONTEXT_ID,
        Account { lamports: LAMPORTS_PER_SOL, data: vec![0; 64], owner: MAGIC_ID, ..Default::default() },
    )
    .unwrap();
    svm
}

/// Copy `key` from `from` into `to` the way the ER clones a delegated account: same data and
/// lamports, owned by the original owner program (read from the delegation record).
pub fn clone_account(from: &LiteSVM, to: &mut LiteSVM, key: &Address, owner: &Address) {
    let acc = from.get_account(key).expect("account to clone");
    to.set_account(*key, Account { owner: *owner, executable: false, ..acc }).unwrap();
}

pub fn funded(svm: &mut LiteSVM) -> Keypair {
    let kp = Keypair::new();
    svm.airdrop(&kp.pubkey(), 100 * LAMPORTS_PER_SOL).unwrap();
    kp
}

/// Send `ixs` paid by `payer`. Signature checks are off, so any account in `fake_signers`
/// is marked as a signer without a real signature (used to forge callback buffers).
pub fn send(svm: &mut LiteSVM, payer: &Keypair, ixs: &[Instruction], fake_signers: &[Address]) -> TxResult {
    svm.expire_blockhash();
    let ixs: Vec<Instruction> = ixs
        .iter()
        .map(|ix| {
            let mut ix = ix.clone();
            for m in ix.accounts.iter_mut() {
                if fake_signers.contains(&m.pubkey) {
                    m.is_signer = true;
                }
            }
            ix
        })
        .collect();
    let msg = Message::new(&ixs, Some(&payer.pubkey()));
    let mut tx = Transaction::new_unsigned(msg);
    tx.partial_sign(&[payer], svm.latest_blockhash());
    svm.send_transaction(tx)
}

/// [`send`] on the ER simulation, enforcing the ER engine's account rule (magicblock-engine
/// `access_is_valid`): every writable account other than the fee payer must be delegated
/// (`delegated`) or the Magic context. Signing does not exempt an account. Anything else (for
/// example a base-layer SPL vault) is rejected with `InvalidWritableAccount`. (The engine checks
/// after execution and discards the result; here nothing runs.)
pub fn send_er(svm: &mut LiteSVM, payer: &Keypair, ixs: &[Instruction], delegated: &[Address]) -> TxResult {
    let blocked = ixs.iter().flat_map(|ix| &ix.accounts).any(|m| {
        m.is_writable && m.pubkey != payer.pubkey() && m.pubkey != MAGIC_CONTEXT_ID && !delegated.contains(&m.pubkey)
    });
    if blocked {
        return Err(FailedTransactionMetadata { err: TransactionError::InvalidWritableAccount, meta: Default::default() });
    }
    send(svm, payer, ixs, &[])
}

/// The `InstructionError` of a failed transaction (panics if it succeeded).
pub fn ix_err(res: TxResult) -> InstructionError {
    match res {
        Ok(meta) => panic!("expected failure, got success:\n{}", meta.logs.join("\n")),
        Err(f) => match f.err {
            TransactionError::InstructionError(_, e) => e,
            other => panic!("expected instruction error, got {other:?}\n{}", f.meta.logs.join("\n")),
        },
    }
}

pub fn ok(res: TxResult) -> TransactionMetadata {
    res.unwrap_or_else(|f| panic!("transaction failed: {:?}\n{}", f.err, f.meta.logs.join("\n")))
}

// ---------------------------------------------------------------------------------------------
// Mock Magic program
// ---------------------------------------------------------------------------------------------

/// One CPI received by the mock Magic program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordedIntent {
    pub data: Vec<u8>,
    /// `(key, is_signer, is_writable)` per instruction account.
    pub accounts: Vec<(Address, bool, bool)>,
}

thread_local! {
    static INTENTS: RefCell<Vec<RecordedIntent>> = const { RefCell::new(Vec::new()) };
}

/// Drain the intents recorded on this thread since the last call.
pub fn take_intents() -> Vec<RecordedIntent> {
    INTENTS.with(|v| std::mem::take(&mut *v.borrow_mut()))
}

declare_process_instruction!(MockMagic, 150, |invoke_context| {
    let ix = invoke_context.transaction_context.get_current_instruction_context()?;
    let data = ix.get_instruction_data().to_vec();
    // Reject anything that is not a well-formed `ScheduleIntentBundle`, like the real program.
    match bincode::deserialize::<magic_api::instruction::MagicBlockInstruction>(&data) {
        Ok(magic_api::instruction::MagicBlockInstruction::ScheduleIntentBundle(_)) => {}
        _ => return Err(InstructionError::InvalidInstructionData),
    }
    let mut accounts = Vec::new();
    for i in 0..ix.get_number_of_instruction_accounts() {
        accounts.push((
            *ix.get_key_of_instruction_account(i)?,
            ix.is_instruction_account_signer(i)?,
            ix.is_instruction_account_writable(i)?,
        ));
    }
    if !accounts.first().is_some_and(|a| a.1) {
        return Err(InstructionError::MissingRequiredSignature);
    }
    INTENTS.with(|v| v.borrow_mut().push(RecordedIntent { data, accounts }));
    Ok(())
});

// ---------------------------------------------------------------------------------------------
// Reference encodings (oracle)
// ---------------------------------------------------------------------------------------------

pub mod oracle {
    use super::*;
    use magic_api::args::{CommitAndUndelegateArgs, CommitTypeArgs, MagicIntentBundleArgs, UndelegateTypeArgs};
    use magic_api::instruction::MagicBlockInstruction;

    /// Delegate instruction data: `0u64` discriminator + Borsh `DelegateArgs`.
    pub fn delegate_data(commit_frequency_ms: u32, seeds: &[Vec<u8>], validator: Option<Address>) -> Vec<u8> {
        let args = dlp_api::args::DelegateArgs {
            commit_frequency_ms,
            seeds: seeds.to_vec(),
            validator,
        };
        let mut data = 0u64.to_le_bytes().to_vec();
        data.extend(borsh::to_vec(&args).unwrap());
        data
    }

    /// `ScheduleIntentBundle` for accounts at indices `2..2+n` (after payer and magic context).
    pub fn intent_data(n: u8, undelegate: bool) -> Vec<u8> {
        let indices: Vec<u8> = (2..2 + n).collect();
        let mut args = MagicIntentBundleArgs::default();
        if undelegate {
            args.commit_and_undelegate = Some(CommitAndUndelegateArgs {
                commit_type: CommitTypeArgs::Standalone(indices),
                undelegate_type: UndelegateTypeArgs::Standalone,
            });
        } else {
            args.commit = Some(CommitTypeArgs::Standalone(indices));
        }
        bincode::serialize(&MagicBlockInstruction::ScheduleIntentBundle(args)).unwrap()
    }

    /// Undelegate callback data: discriminator + Borsh `Vec<Vec<u8>>`.
    pub fn callback_data(seeds: &[Vec<u8>]) -> Vec<u8> {
        let mut data = UNDELEGATE_DISC.to_vec();
        data.extend(borsh::to_vec(&seeds.to_vec()).unwrap());
        data
    }
}

// ---------------------------------------------------------------------------------------------
// Counter example
// ---------------------------------------------------------------------------------------------

pub mod counter {
    use super::*;

    pub const SIZE: usize = 144;

    pub fn address(seeds: &[Vec<u8>]) -> (Address, u8) {
        let refs: Vec<&[u8]> = seeds.iter().map(|s| s.as_slice()).collect();
        pda(&refs, &COUNTER_ID)
    }

    /// `[0, n_seeds, seed_len[4], seeds[4][32]]`.
    pub fn init_data(seeds: &[Vec<u8>]) -> Vec<u8> {
        let mut data = vec![0u8; 134];
        data[1] = seeds.len() as u8;
        for (i, s) in seeds.iter().enumerate() {
            data[2 + i] = s.len() as u8;
            data[6 + 32 * i..6 + 32 * i + s.len()].copy_from_slice(s);
        }
        data
    }

    pub fn init(payer: &Address, seeds: &[Vec<u8>]) -> Instruction {
        let (counter, _) = address(seeds);
        Instruction::new_with_bytes(
            COUNTER_ID,
            &init_data(seeds),
            vec![AccountMeta::new(*payer, true), AccountMeta::new(counter, false), AccountMeta::new_readonly(SYSTEM_ID, false)],
        )
    }

    pub fn increment(counter: &Address) -> Instruction {
        Instruction::new_with_bytes(COUNTER_ID, &[1], vec![AccountMeta::new(*counter, false)])
    }

    pub fn delegate_accounts(payer: &Address, counter: &Address) -> Vec<AccountMeta> {
        vec![
            AccountMeta::new(*payer, true),
            AccountMeta::new(*counter, false),
            AccountMeta::new_readonly(COUNTER_ID, false),
            AccountMeta::new(pda(&[b"buffer", counter.as_ref()], &COUNTER_ID).0, false),
            AccountMeta::new(dlp_api::pda::delegation_record_pda_from_delegated_account(counter), false),
            AccountMeta::new(dlp_api::pda::delegation_metadata_pda_from_delegated_account(counter), false),
            AccountMeta::new_readonly(SYSTEM_ID, false),
            AccountMeta::new_readonly(DLP_ID, false),
        ]
    }

    pub fn delegate_data(commit_frequency_ms: u32, validator: Option<Address>) -> Vec<u8> {
        let mut data = vec![2];
        data.extend(commit_frequency_ms.to_le_bytes());
        match validator {
            Some(v) => {
                data.push(1);
                data.extend(v.to_bytes());
            }
            None => data.push(0),
        }
        data
    }

    pub fn delegate(payer: &Address, counter: &Address, commit_frequency_ms: u32, validator: Option<Address>) -> Instruction {
        Instruction::new_with_bytes(COUNTER_ID, &delegate_data(commit_frequency_ms, validator), delegate_accounts(payer, counter))
    }

    /// Op 3 (commit) or 4 (commit + undelegate) for 1–3 counters.
    pub fn commit(payer: &Address, counters: &[Address], undelegate: bool) -> Instruction {
        let mut accounts = vec![
            AccountMeta::new(*payer, true),
            AccountMeta::new_readonly(MAGIC_ID, false),
            AccountMeta::new(MAGIC_CONTEXT_ID, false),
        ];
        accounts.extend(counters.iter().map(|c| AccountMeta::new(*c, false)));
        Instruction::new_with_bytes(COUNTER_ID, &[if undelegate { 4 } else { 3 }], accounts)
    }

    /// The callback as the delegation program sends it (`buffer` must sign).
    pub fn callback(counter: &Address, buffer: &Address, payer: &Address, seeds: &[Vec<u8>]) -> Instruction {
        Instruction::new_with_bytes(
            COUNTER_ID,
            &oracle::callback_data(seeds),
            vec![
                AccountMeta::new(*counter, false),
                AccountMeta::new(*buffer, true),
                AccountMeta::new(*payer, true),
                AccountMeta::new_readonly(SYSTEM_ID, false),
            ],
        )
    }

    pub fn count(svm: &LiteSVM, counter: &Address) -> u64 {
        let acc = svm.get_account(counter).expect("counter");
        u64::from_le_bytes(acc.data[0..8].try_into().unwrap())
    }
}

// ---------------------------------------------------------------------------------------------
// Validator (base layer side of the ER lifecycle, real delegation program)
// ---------------------------------------------------------------------------------------------

/// The ER validator identity, acting on the base layer through the real delegation program.
pub struct Validator {
    pub identity: Keypair,
}

impl Validator {
    /// A validator with a funded identity and its fees vault PDA in place.
    pub fn new(base: &mut LiteSVM) -> Self {
        let identity = funded(base);
        let vault = dlp_api::pda::validator_fees_vault_pda_from_validator(&identity.pubkey());
        let rent = base.minimum_balance_for_rent_exemption(0);
        base.set_account(vault, Account { lamports: rent, owner: DLP_ID, ..Default::default() }).unwrap();
        Validator { identity }
    }

    pub fn pubkey(&self) -> Address {
        self.identity.pubkey()
    }

    /// Commit `data`/`lamports` for `account` (owned by `owner`), finalize, and optionally
    /// undelegate (which makes the delegation program call the owner's callback).
    pub fn settle(
        &self,
        base: &mut LiteSVM,
        account: &Address,
        owner: &Address,
        data: Vec<u8>,
        lamports: u64,
        commit_id: u64,
        undelegate: bool,
        rent_payer: &Address,
    ) -> TxResult {
        use dlp_api::instruction_builder as dlp;
        let v = self.pubkey();
        let args = dlp_api::args::CommitStateArgs { nonce: commit_id, lamports, allow_undelegation: undelegate, data };
        let mut ixs = vec![dlp::commit_state(v, *account, *owner, args), dlp::finalize(v, *account)];
        if undelegate {
            ixs.push(dlp::undelegate(v, *account, *owner, *rent_payer));
        }
        send(base, &self.identity, &ixs, &[])
    }
}
