/-
  MagicCLOB.Entrypoint
  `dispatch`: the whole CLOB program for one `ClobConfig`. A program is

  ```lean
  def entrypoint (input : Ptr) : SolanaM Unit := do
    let (n, a0, ix, progId) ← Input.parseIxOnly input
    dispatch n a0 ix progId
  ```

  Instructions (first data byte is the opcode; W = writable, S = signer; integers LE):

  | op | name                | accounts                                                         | data                                   |
  |----|---------------------|------------------------------------------------------------------|----------------------------------------|
  | 0  | InitMarket          | payer(W,S), market(W), system_program, base_mint, quote_mint,    | [0, bump u8]                           |
  |    |                     | base_vault, quote_vault                                          |                                        |
  | 1  | (removed in v2)     | phase-02 RegisterDeposit; now `InvalidInstructionData`           |                                        |
  | 2  | PlaceOrder          | trader(S), market(W)                                             | [2, side u8, price u64, qty u64]       |
  | 3  | CancelOrder         | trader(S), market(W)                                             | [3, order_id u64]                      |
  | 4  | Delegate            | payer(W,S), market(W), owner_program, buffer(W),                 | [4, has_validator u8, validator 32B?]  |
  |    |                     | delegation_record(W), delegation_metadata(W), system_program,    |                                        |
  |    |                     | delegation_program                                               |                                        |
  | 5  | Commit              | payer(W,S), market(W), magic_program, magic_context(W)           | [5]                                    |
  | 6  | CommitAndUndelegate | payer(W,S), market(W), magic_program, magic_context(W)           | [6]                                    |
  | 7  | Deposit             | trader(S), market(W), trader_token(W), vault(W), mint,           | [7, asset u8, amount u64]              |
  |    |                     | token_program                                                    |                                        |
  | 8  | Withdraw            | trader(S), market(W), dst(W), vault(W), mint, token_program,     | [8, asset u8, amount u64]              |
  |    |                     | vault_authority                                                  |                                        |
  | —  | Undelegate callback | market(W), buffer(S), payer(W,S), system_program                 | UNDELEGATE_DISC ++ borsh(seeds)        |

  `ts/README.md` is the full client contract (errors, layout JSON).
-/
import LeanSVM.Runtime
import LeanSVM.Input
import MagicSVM.Undelegate
import MagicCLOB.Handlers

open LeanSVM

namespace MagicSVM.Clob

variable [ClobConfig]

@[inline] def dispatch (n : UInt64) (a0 : AccountView) (ix : ByteSlice) (progId : Ptr) : SolanaM Unit := do
  if (← tryHandleUndelegate n a0 ix progId marketSize) then return ()
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    handleInitMarket a0 progId ix.ptr ix.len
  else if op == 2 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    processPlaceOrder a0 (← AccountView.nextCursor a0) progId ix.ptr ix.len
  else if op == 3 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    processCancelOrder a0 (← AccountView.nextCursor a0) progId ix.ptr ix.len
  else if op == 4 then
    SolanaM.require (n >= 8) Err.notEnoughAccountKeys
    handleDelegate a0 progId ix.ptr ix.len
  else if op == 5 || op == 6 then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    handleCommit a0 progId (op == 6)
  else if op == 7 then
    SolanaM.require (n >= 6) Err.notEnoughAccountKeys
    handleDeposit a0 progId ix.ptr ix.len
  else if op == 8 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    handleWithdraw a0 progId ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

end MagicSVM.Clob
