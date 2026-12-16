/-
  MagicCLOB.Proofs.Guards
  Guard theorems on the real `SolanaM` handlers, for every `ClobConfig`: each bad input is
  rejected with an exact error code before anything is written (the returned `SvmState` is the
  input state). Built on the step lemmas in `MagicSVM.Proofs.Guard`.

  Failures after the collateral lock (inside `matchLoop`) are not covered here; Solana rolls back
  the whole transaction on any error.
-/
import MagicSVM.Proofs.Guard
import MagicCLOB.Handlers

open LeanSVM
open MagicSVM.Proofs

namespace MagicSVM.Clob.Proofs

variable [ClobConfig]

/-- What `checkMarket` (plus the duplicate check before it) accepts. -/
structure MarketOk (market progId : UInt64) (s : SvmState) : Prop where
  nonDup   : s.readU8 market = ABI.nonDupMarker
  writable : s.readU8 (market + ABI.accIsWritableOffset) ≠ 0
  owner0   : s.readU64 (market + ABI.accOwnerOffset) = s.readU64 progId
  owner1   : s.readU64 (market + ABI.accOwnerOffset + 8) = s.readU64 (progId + 8)
  owner2   : s.readU64 (market + ABI.accOwnerOffset + 16) = s.readU64 (progId + 16)
  owner3   : s.readU64 (market + ABI.accOwnerOffset + 24) = s.readU64 (progId + 24)
  size     : s.readU64 (market + ABI.accDataLenOffset) = marketSize
  init     : s.readU8 (market + ABI.accDataOffset) = 1

omit [ClobConfig] in
theorem isWritable_eq (acc : AccountView) (s : SvmState) :
    AccountView.isWritable acc s = .ok (s.readU8 (acc + ABI.accIsWritableOffset) != 0) s := by
  unfold AccountView.isWritable rawLoadU8
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure]

theorem checkMarket_ok {market progId : UInt64} {s : SvmState} (h : MarketOk market progId s) :
    checkMarket market progId s = .ok () s := by
  unfold checkMarket AccountView.isWritable AccountView.dataLen AccountView.readDataU8 rawLoadU8 rawLoadU64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, h.writable, h.size, h.init,
    show offInit = 0 from rfl,
    pubkeyEq_true (p1 := AccountView.ownerPtr market) h.owner0 h.owner1 h.owner2 h.owner3]

omit [ClobConfig] in
theorem loadU8_eq (p off : UInt64) (s : SvmState) : loadU8 p off s = .ok (s.readU8 (p + off)) s := rfl

omit [ClobConfig] in
theorem loadU64_eq (p off : UInt64) (s : SvmState) : loadU64 p off s = .ok (s.readU64 (p + off)) s := rfl

/-- Prefix shared by place and cancel: length, duplicates, signer, `checkMarket` all pass. -/
theorem traderPrefix_ok {trader market progId ixLen minLen : UInt64} {s : SvmState} {α : Type}
    (rest : SolanaM α) (hlen : ixLen ≥ minLen) (hndT : s.readU8 trader = ABI.nonDupMarker)
    (hsig : s.readU8 (trader + ABI.accIsSignerOffset) ≠ 0) (hm : MarketOk market progId s) :
    (do
      SolanaM.require (ixLen >= minLen) Err.invalidInstructionData
      AccountView.requireNonDup trader
      AccountView.requireNonDup market
      SolanaM.require (← AccountView.isSigner trader) Err.missingRequiredSignature
      checkMarket market progId
      rest) s = rest s := by
  rw [bind_ok (require_true s (decide_eq_true hlen)), bind_ok (requireNonDup_ok hndT),
    bind_ok (requireNonDup_ok hm.nonDup), bind_ok (isSigner_eq trader s),
    bind_ok (require_true s (bne_iff_ne.mpr hsig)), bind_ok (checkMarket_ok hm)]

/-- **THEOREM 12 (`placeOrder_rejects_dup_market`)** -/
theorem placeOrder_rejects_dup_market (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 18) (hndT : s.readU8 trader = ABI.nonDupMarker)
    (hdupM : s.readU8 market ≠ ABI.nonDupMarker) :
    SolanaM.runEntry (processPlaceOrder trader market progId ixPtr ixLen) s = (Err.invalidAccountData, s) := by
  refine runEntry_of_err ?_ (by decide)
  unfold processPlaceOrder
  rw [bind_ok (require_true s (decide_eq_true hlen)), bind_ok (requireNonDup_ok hndT)]
  exact bind_err (requireNonDup_err hdupM)

/-- **THEOREM 13 (`placeOrder_rejects_non_signer`)** -/
theorem placeOrder_rejects_non_signer (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 18) (hndT : s.readU8 trader = ABI.nonDupMarker)
    (hndM : s.readU8 market = ABI.nonDupMarker) (hnosig : s.readU8 (trader + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (processPlaceOrder trader market progId ixPtr ixLen) s =
      (Err.missingRequiredSignature, s) := by
  refine runEntry_of_err ?_ (by decide)
  unfold processPlaceOrder
  rw [bind_ok (require_true s (decide_eq_true hlen)), bind_ok (requireNonDup_ok hndT),
    bind_ok (requireNonDup_ok hndM), bind_ok (isSigner_eq trader s)]
  simp only [hnosig, bne_self_eq_false]
  exact bind_err (require_false s rfl)

/-- **THEOREM 14 (`placeOrder_rejects_wrong_owner`)**: if any word of `market.owner` differs from
    `progId`, place-order fails with `IllegalOwner` before writing. -/
theorem placeOrder_rejects_wrong_owner (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 18) (hndT : s.readU8 trader = ABI.nonDupMarker)
    (hndM : s.readU8 market = ABI.nonDupMarker) (hsig : s.readU8 (trader + ABI.accIsSignerOffset) ≠ 0)
    (hwrt : s.readU8 (market + ABI.accIsWritableOffset) ≠ 0)
    (hne : s.readU64 (market + ABI.accOwnerOffset) ≠ s.readU64 progId ∨
           s.readU64 (market + ABI.accOwnerOffset + 8) ≠ s.readU64 (progId + 8) ∨
           s.readU64 (market + ABI.accOwnerOffset + 16) ≠ s.readU64 (progId + 16) ∨
           s.readU64 (market + ABI.accOwnerOffset + 24) ≠ s.readU64 (progId + 24)) :
    SolanaM.runEntry (processPlaceOrder trader market progId ixPtr ixLen) s = (Err.illegalOwner, s) := by
  refine runEntry_of_err ?_ (by decide)
  unfold processPlaceOrder
  rw [bind_ok (require_true s (decide_eq_true hlen)), bind_ok (requireNonDup_ok hndT),
    bind_ok (requireNonDup_ok hndM), bind_ok (isSigner_eq trader s),
    bind_ok (require_true s (bne_iff_ne.mpr hsig))]
  refine bind_err ?_
  unfold checkMarket
  rw [bind_ok (isWritable_eq market s), bind_ok (require_true s (bne_iff_ne.mpr hwrt)),
    bind_ok (pubkeyEq_false (p1 := AccountView.ownerPtr market) hne)]
  exact bind_err (require_false s rfl)

/-- **THEOREM 15 (`placeOrder_rejects_invalid_side`)** -/
theorem placeOrder_rejects_invalid_side (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 18) (hndT : s.readU8 trader = ABI.nonDupMarker)
    (hsig : s.readU8 (trader + ABI.accIsSignerOffset) ≠ 0) (hm : MarketOk market progId s)
    (hbadSide : ¬ (s.readU8 (ixPtr + 1) ≤ 1)) :
    SolanaM.runEntry (processPlaceOrder trader market progId ixPtr ixLen) s = (Err.invalidArgument, s) := by
  refine runEntry_of_err ?_ (by decide)
  unfold processPlaceOrder
  rw [traderPrefix_ok _ hlen hndT hsig hm, bind_ok (loadU8_eq ..), bind_ok (loadU64_eq ..),
    bind_ok (loadU64_eq ..)]
  exact bind_err (require_false s (decide_eq_false hbadSide))

/-- **THEOREM 16 (`placeOrder_rejects_zero_price`)** -/
theorem placeOrder_rejects_zero_price (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 18) (hndT : s.readU8 trader = ABI.nonDupMarker)
    (hsig : s.readU8 (trader + ABI.accIsSignerOffset) ≠ 0) (hm : MarketOk market progId s)
    (hside : s.readU8 (ixPtr + 1) ≤ 1) (hprice0 : s.readU64 (ixPtr + 2) = 0) :
    SolanaM.runEntry (processPlaceOrder trader market progId ixPtr ixLen) s = (Err.invalidArgument, s) := by
  refine runEntry_of_err ?_ (by decide)
  unfold processPlaceOrder
  rw [traderPrefix_ok _ hlen hndT hsig hm, bind_ok (loadU8_eq ..), bind_ok (loadU64_eq ..),
    bind_ok (loadU64_eq ..), bind_ok (require_true s (decide_eq_true hside))]
  exact bind_err (require_false s (by simp [hprice0]))

/-- **THEOREM 17 (`placeOrder_rejects_zero_qty`)** -/
theorem placeOrder_rejects_zero_qty (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 18) (hndT : s.readU8 trader = ABI.nonDupMarker)
    (hsig : s.readU8 (trader + ABI.accIsSignerOffset) ≠ 0) (hm : MarketOk market progId s)
    (hside : s.readU8 (ixPtr + 1) ≤ 1) (hqty0 : s.readU64 (ixPtr + 10) = 0) :
    SolanaM.runEntry (processPlaceOrder trader market progId ixPtr ixLen) s = (Err.invalidArgument, s) := by
  refine runEntry_of_err ?_ (by decide)
  unfold processPlaceOrder
  rw [traderPrefix_ok _ hlen hndT hsig hm, bind_ok (loadU8_eq ..), bind_ok (loadU64_eq ..),
    bind_ok (loadU64_eq ..), bind_ok (require_true s (decide_eq_true hside))]
  exact bind_err (require_false s (by simp [hqty0]))

/-- **THEOREM 18 (`placeOrder_rejects_notional_overflow`)**: positive `price` and `qty` whose
    product overflows `u64` are rejected with `ArithmeticOverflow` before any write. -/
theorem placeOrder_rejects_notional_overflow (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 18) (hndT : s.readU8 trader = ABI.nonDupMarker)
    (hsig : s.readU8 (trader + ABI.accIsSignerOffset) ≠ 0) (hm : MarketOk market progId s)
    (hside : s.readU8 (ixPtr + 1) ≤ 1) (hpPos : s.readU64 (ixPtr + 2) > 0) (hqPos : s.readU64 (ixPtr + 10) > 0)
    (hovf : (s.readU64 (ixPtr + 2) * s.readU64 (ixPtr + 10)) / s.readU64 (ixPtr + 2) ≠ s.readU64 (ixPtr + 10)) :
    SolanaM.runEntry (processPlaceOrder trader market progId ixPtr ixLen) s = (Err.arithmeticOverflow, s) := by
  refine runEntry_of_err ?_ (by decide)
  unfold processPlaceOrder
  rw [traderPrefix_ok _ hlen hndT hsig hm, bind_ok (loadU8_eq ..), bind_ok (loadU64_eq ..),
    bind_ok (loadU64_eq ..), bind_ok (require_true s (decide_eq_true hside)),
    bind_ok (require_true s (by simp [hpPos, hqPos]))]
  have hpNe0 : s.readU64 (ixPtr + 2) ≠ 0 := by
    intro hz
    have := UInt64.lt_iff_toNat_lt.mp hpPos
    rw [hz] at this
    exact Nat.lt_irrefl _ this
  refine bind_err ?_
  unfold checkedMul64
  simp [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.fail, SolanaM.require, hpNe0, hovf]

/-- **THEOREM 19 (`cancelOrder_rejects_non_signer`)** -/
theorem cancelOrder_rejects_non_signer (trader market progId ixPtr ixLen : UInt64) (s : SvmState)
    (hlen : ixLen ≥ 9) (hndT : s.readU8 trader = ABI.nonDupMarker)
    (hndM : s.readU8 market = ABI.nonDupMarker) (hnosig : s.readU8 (trader + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (processCancelOrder trader market progId ixPtr ixLen) s =
      (Err.missingRequiredSignature, s) := by
  refine runEntry_of_err ?_ (by decide)
  unfold processCancelOrder
  rw [bind_ok (require_true s (decide_eq_true hlen)), bind_ok (requireNonDup_ok hndT),
    bind_ok (requireNonDup_ok hndM), bind_ok (isSigner_eq trader s)]
  simp only [hnosig, bne_self_eq_false]
  exact bind_err (require_false s rfl)

/-- **THEOREM 20 (`commit_has_no_authority_gate`)**: for a valid market, commit and
    commit+undelegate go straight to MagicSVM's `ScheduleIntentBundle` CPI, whoever the payer is
    (no hypothesis on `payer`). MagicSVM then requires only that the payer signs
    (`scheduleIntentBundle_rejects_unsigned_payer`), as in ephemeral-rollups-sdk. -/
theorem commit_has_no_authority_gate (payer market magicProg magicCtx progId : UInt64) (undelegate : Bool)
    (s : SvmState) (hm : MarketOk market progId s) :
    processCommit payer market magicProg magicCtx progId undelegate s =
      (if undelegate then commitAndUndelegate1 payer market magicProg magicCtx
       else commit1 payer market magicProg magicCtx) s := by
  unfold processCommit
  rw [bind_ok (requireNonDup_ok hm.nonDup), bind_ok (checkMarket_ok hm)]

/-- No duplicate entries among the six accounts deposit and withdraw share. -/
structure TransferAccountsOk (trader market user vault mint tokenProg : UInt64) (s : SvmState) : Prop where
  trader    : s.readU8 trader = ABI.nonDupMarker
  market    : s.readU8 market = ABI.nonDupMarker
  user      : s.readU8 user = ABI.nonDupMarker
  vault     : s.readU8 vault = ABI.nonDupMarker
  mint      : s.readU8 mint = ABI.nonDupMarker
  tokenProg : s.readU8 tokenProg = ABI.nonDupMarker

/-- `checkTransfer` on a market not owned by this program (for example delegated: owned by the
    delegation program) fails with `IllegalOwner` before anything is written. -/
theorem checkTransfer_rejects_wrong_owner (trader market user vault mint tokenProg progId ixPtr ixLen : UInt64)
    (s : SvmState) (hlen : ixLen ≥ 10) (hnd : TransferAccountsOk trader market user vault mint tokenProg s)
    (hsig : s.readU8 (trader + ABI.accIsSignerOffset) ≠ 0)
    (hwrt : s.readU8 (market + ABI.accIsWritableOffset) ≠ 0)
    (hne : s.readU64 (market + ABI.accOwnerOffset) ≠ s.readU64 progId ∨
           s.readU64 (market + ABI.accOwnerOffset + 8) ≠ s.readU64 (progId + 8) ∨
           s.readU64 (market + ABI.accOwnerOffset + 16) ≠ s.readU64 (progId + 16) ∨
           s.readU64 (market + ABI.accOwnerOffset + 24) ≠ s.readU64 (progId + 24)) :
    checkTransfer trader market user vault mint tokenProg progId ixPtr ixLen s = .err Err.illegalOwner s := by
  unfold checkTransfer
  rw [bind_ok (require_true s (decide_eq_true hlen)), bind_ok (requireNonDup_ok hnd.trader),
    bind_ok (requireNonDup_ok hnd.market), bind_ok (requireNonDup_ok hnd.user),
    bind_ok (requireNonDup_ok hnd.vault), bind_ok (requireNonDup_ok hnd.mint),
    bind_ok (requireNonDup_ok hnd.tokenProg), bind_ok (isSigner_eq trader s),
    bind_ok (require_true s (bne_iff_ne.mpr hsig))]
  refine bind_err ?_
  unfold checkMarket
  rw [bind_ok (isWritable_eq market s), bind_ok (require_true s (bne_iff_ne.mpr hwrt)),
    bind_ok (pubkeyEq_false (p1 := AccountView.ownerPtr market) hne)]
  exact bind_err (require_false s rfl)

/-- **THEOREM 30 (`deposit_rejects_delegated_market`)**: a deposit against a market this program
    does not own (on the base layer while delegated) fails with `IllegalOwner`, state unchanged. -/
theorem deposit_rejects_delegated_market (trader market src vault mint tokenProg progId ixPtr ixLen : UInt64)
    (s : SvmState) (hlen : ixLen ≥ 10) (hnd : TransferAccountsOk trader market src vault mint tokenProg s)
    (hsig : s.readU8 (trader + ABI.accIsSignerOffset) ≠ 0)
    (hwrt : s.readU8 (market + ABI.accIsWritableOffset) ≠ 0)
    (hne : s.readU64 (market + ABI.accOwnerOffset) ≠ s.readU64 progId ∨
           s.readU64 (market + ABI.accOwnerOffset + 8) ≠ s.readU64 (progId + 8) ∨
           s.readU64 (market + ABI.accOwnerOffset + 16) ≠ s.readU64 (progId + 16) ∨
           s.readU64 (market + ABI.accOwnerOffset + 24) ≠ s.readU64 (progId + 24)) :
    SolanaM.runEntry (processDeposit trader market src vault mint tokenProg progId ixPtr ixLen) s =
      (Err.illegalOwner, s) := by
  refine runEntry_of_err ?_ (by decide)
  unfold processDeposit
  exact bind_err (checkTransfer_rejects_wrong_owner _ _ _ _ _ _ _ _ _ s hlen hnd hsig hwrt hne)

/-- **THEOREM 31 (`withdraw_rejects_delegated_market`)**: the same for withdrawals, so stale base
    balances can never be withdrawn while the market is delegated. -/
theorem withdraw_rejects_delegated_market
    (trader market dst vault mint tokenProg vaultAuth progId ixPtr ixLen : UInt64)
    (s : SvmState) (hlen : ixLen ≥ 10) (hnd : TransferAccountsOk trader market dst vault mint tokenProg s)
    (hsig : s.readU8 (trader + ABI.accIsSignerOffset) ≠ 0)
    (hwrt : s.readU8 (market + ABI.accIsWritableOffset) ≠ 0)
    (hne : s.readU64 (market + ABI.accOwnerOffset) ≠ s.readU64 progId ∨
           s.readU64 (market + ABI.accOwnerOffset + 8) ≠ s.readU64 (progId + 8) ∨
           s.readU64 (market + ABI.accOwnerOffset + 16) ≠ s.readU64 (progId + 16) ∨
           s.readU64 (market + ABI.accOwnerOffset + 24) ≠ s.readU64 (progId + 24)) :
    SolanaM.runEntry (processWithdraw trader market dst vault mint tokenProg vaultAuth progId ixPtr ixLen) s =
      (Err.illegalOwner, s) := by
  refine runEntry_of_err ?_ (by decide)
  unfold processWithdraw
  exact bind_err (checkTransfer_rejects_wrong_owner _ _ _ _ _ _ _ _ _ s hlen hnd hsig hwrt hne)

/-- **THEOREM 32 (`deposit_rejects_zero_amount`)**: a zero-amount deposit fails with
    `InvalidArgument` before anything is written, so it can never register a trader. -/
theorem deposit_rejects_zero_amount (trader market src vault mint tokenProg progId ixPtr ixLen : UInt64)
    (s : SvmState) (hlen : ixLen ≥ 10) (hnd : TransferAccountsOk trader market src vault mint tokenProg s)
    (hsig : s.readU8 (trader + ABI.accIsSignerOffset) ≠ 0) (hm : MarketOk market progId s)
    (hasset : s.readU8 (ixPtr + 1) ≤ ASSET_QUOTE) (hzero : s.readU64 (ixPtr + 2) = 0) :
    SolanaM.runEntry (processDeposit trader market src vault mint tokenProg progId ixPtr ixLen) s =
      (Err.invalidArgument, s) := by
  refine runEntry_of_err ?_ (by decide)
  unfold processDeposit
  refine bind_err ?_
  unfold checkTransfer
  rw [bind_ok (require_true s (decide_eq_true hlen)), bind_ok (requireNonDup_ok hnd.trader),
    bind_ok (requireNonDup_ok hnd.market), bind_ok (requireNonDup_ok hnd.user),
    bind_ok (requireNonDup_ok hnd.vault), bind_ok (requireNonDup_ok hnd.mint),
    bind_ok (requireNonDup_ok hnd.tokenProg), bind_ok (isSigner_eq trader s),
    bind_ok (require_true s (bne_iff_ne.mpr hsig)), bind_ok (checkMarket_ok hm), bind_ok (loadU8_eq ..),
    bind_ok (require_true s (decide_eq_true hasset)), bind_ok (loadU64_eq ..)]
  exact bind_err (require_false s (by simp [hzero]))

/-- **THEOREM 33 (`withdraw_rejects_non_signer`)**: only the trader itself can withdraw. -/
theorem withdraw_rejects_non_signer (trader market dst vault mint tokenProg vaultAuth progId ixPtr ixLen : UInt64)
    (s : SvmState) (hlen : ixLen ≥ 10) (hnd : TransferAccountsOk trader market dst vault mint tokenProg s)
    (hnosig : s.readU8 (trader + ABI.accIsSignerOffset) = 0) :
    SolanaM.runEntry (processWithdraw trader market dst vault mint tokenProg vaultAuth progId ixPtr ixLen) s =
      (Err.missingRequiredSignature, s) := by
  refine runEntry_of_err ?_ (by decide)
  unfold processWithdraw
  refine bind_err ?_
  unfold checkTransfer
  rw [bind_ok (require_true s (decide_eq_true hlen)), bind_ok (requireNonDup_ok hnd.trader),
    bind_ok (requireNonDup_ok hnd.market), bind_ok (requireNonDup_ok hnd.user),
    bind_ok (requireNonDup_ok hnd.vault), bind_ok (requireNonDup_ok hnd.mint),
    bind_ok (requireNonDup_ok hnd.tokenProg), bind_ok (isSigner_eq trader s)]
  simp only [hnosig, bne_self_eq_false]
  exact bind_err (require_false s rfl)

end MagicSVM.Clob.Proofs
