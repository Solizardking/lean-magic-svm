//! Classic SPL Token helpers against the real token programs LiteSVM ships (`TokenkegQ…` and
//! Token-2022). Mints and token accounts are created and moved with real instructions; nothing
//! is mocked.

use spl_token_interface::instruction as spl;

use super::*;

pub const TOKEN_ID: Address = Address::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
pub const TOKEN_2022_ID: Address = Address::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
pub const ATA_ID: Address = Address::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
pub const MINT_LEN: usize = 82;
pub const ACCOUNT_LEN: usize = 165;

/// `spl-token-interface` builders only accept the classic program id; Token-2022 shares the
/// base instruction encodings, so retarget the instruction.
fn on(mut ix: Instruction, program: &Address) -> Instruction {
    ix.program_id = *program;
    ix
}

/// System `CreateAccount` (bincode: `u32 0, lamports u64, space u64, owner`).
fn create_account_ix(payer: &Address, new: &Address, lamports: u64, space: u64, owner: &Address) -> Instruction {
    let mut data = 0u32.to_le_bytes().to_vec();
    data.extend(lamports.to_le_bytes());
    data.extend(space.to_le_bytes());
    data.extend(owner.to_bytes());
    Instruction::new_with_bytes(SYSTEM_ID, &data, vec![AccountMeta::new(*payer, true), AccountMeta::new(*new, true)])
}

fn send_signed(svm: &mut LiteSVM, payer: &Keypair, ixs: &[Instruction], extra: &Keypair) {
    svm.expire_blockhash();
    let tx = Transaction::new_signed_with_payer(ixs, Some(&payer.pubkey()), &[payer, extra], svm.latest_blockhash());
    ok(svm.send_transaction(tx));
}

/// A mint at `mint` (keypair, so addresses are deterministic) under `program`.
pub fn create_mint(svm: &mut LiteSVM, payer: &Keypair, mint: &Keypair, authority: &Address, decimals: u8, program: &Address) {
    let rent = svm.minimum_balance_for_rent_exemption(MINT_LEN);
    let init = spl::initialize_mint2(&TOKEN_ID, &mint.pubkey(), authority, None, decimals).unwrap();
    let ixs = [create_account_ix(&payer.pubkey(), &mint.pubkey(), rent, MINT_LEN as u64, program), on(init, program)];
    send_signed(svm, payer, &ixs, mint);
}

/// A token account at `account` of `mint`, owned by `owner` (any address, PDAs included).
pub fn create_account(svm: &mut LiteSVM, payer: &Keypair, account: &Keypair, mint: &Address, owner: &Address, program: &Address) {
    let rent = svm.minimum_balance_for_rent_exemption(ACCOUNT_LEN);
    let init = spl::initialize_account3(&TOKEN_ID, &account.pubkey(), mint, owner).unwrap();
    let ixs = [create_account_ix(&payer.pubkey(), &account.pubkey(), rent, ACCOUNT_LEN as u64, program), on(init, program)];
    send_signed(svm, payer, &ixs, account);
}

/// Associated token account of `owner` for a classic SPL `mint`.
pub fn ata(owner: &Address, mint: &Address) -> Address {
    pda(&[owner.as_ref(), TOKEN_ID.as_ref(), mint.as_ref()], &ATA_ID).0
}

/// Create (idempotently) `owner`'s ATA for `mint` through the real ATA program.
pub fn create_ata(svm: &mut LiteSVM, payer: &Keypair, owner: &Address, mint: &Address) -> Address {
    let account = ata(owner, mint);
    let ix = Instruction::new_with_bytes(
        ATA_ID,
        &[1],
        vec![
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new(account, false),
            AccountMeta::new_readonly(*owner, false),
            AccountMeta::new_readonly(*mint, false),
            AccountMeta::new_readonly(SYSTEM_ID, false),
            AccountMeta::new_readonly(TOKEN_ID, false),
        ],
    );
    ok(send(svm, payer, &[ix], &[]));
    account
}

pub fn mint_to(svm: &mut LiteSVM, authority: &Keypair, mint: &Address, dst: &Address, amount: u64) {
    let ix = spl::mint_to(&TOKEN_ID, mint, dst, &authority.pubkey(), &[], amount).unwrap();
    ok(send(svm, authority, &[ix], &[]));
}

/// `TransferChecked` signed by `owner` (used for direct donations to a vault).
pub fn transfer(svm: &mut LiteSVM, owner: &Keypair, src: &Address, mint: &Address, dst: &Address, amount: u64, decimals: u8) -> TxResult {
    let ix = spl::transfer_checked(&TOKEN_ID, src, mint, dst, &owner.pubkey(), &[], amount, decimals).unwrap();
    send(svm, owner, &[ix], &[])
}

pub fn approve(svm: &mut LiteSVM, owner: &Keypair, account: &Address, delegate: &Address, amount: u64) {
    let ix = spl::approve(&TOKEN_ID, account, delegate, &owner.pubkey(), &[], amount).unwrap();
    ok(send(svm, owner, &[ix], &[]));
}

/// `SetAuthority` of `kind` on `account` to `new`, signed by the current authority `owner`.
pub fn set_authority(svm: &mut LiteSVM, owner: &Keypair, account: &Address, new: Option<&Address>, kind: spl::AuthorityType) {
    let ix = spl::set_authority(&TOKEN_ID, account, new, kind, &owner.pubkey(), &[]).unwrap();
    ok(send(svm, owner, &[ix], &[]));
}

/// Token amount (`u64` at offset 64) of a token account.
pub fn amount(svm: &LiteSVM, account: &Address) -> u64 {
    let acc = svm.get_account(account).expect("token account");
    u64::from_le_bytes(acc.data[64..72].try_into().unwrap())
}
