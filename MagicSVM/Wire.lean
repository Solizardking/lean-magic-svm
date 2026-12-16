/-
  MagicSVM.Wire
  Pure reference encoders for every byte string MagicSVM writes on the wire, checked with
  `#guard` against the golden vectors in `vectors/*.json` (produced by the harness from the Rust
  API crates `magicblock-delegation-program-api` and `magicblock-magic-program-api`).

  The on-chain code in `Delegate` / `Intent` writes these layouts with raw stores; the harness
  checks those bytes against the same Rust encoders at runtime (real delegation program,
  recording mock Magic program).
-/
import Lean.Data.Json

namespace MagicSVM.Wire

def uLE (width x : Nat) : List UInt8 :=
  (List.range width).map fun i => ((x >>> (8 * i)) % 256).toUInt8

/-- Borsh / bincode-legacy `Vec<u8>` with a `u32` length (Borsh). -/
def borshBytes (b : List UInt8) : List UInt8 := uLE 4 b.length ++ b

/-- Delegation program `Delegate`: `0u64` discriminator + Borsh `DelegateArgs`. -/
def delegateData (commitFrequencyMs : Nat) (seeds : List (List UInt8)) (validator : Option (List UInt8)) :
    List UInt8 :=
  uLE 8 0 ++ uLE 4 commitFrequencyMs ++ uLE 4 seeds.length ++ seeds.flatMap borshBytes ++
    match validator with
    | none => [0]
    | some v => 1 :: v

/-- `MagicBlockInstruction::ScheduleIntentBundle` (bincode, variant 11) committing the accounts at
    indices `2 … n+1`, optionally undelegating them; no actions. -/
def intentData (n : Nat) (undelegate : Bool) : List UInt8 :=
  let commitType := uLE 4 0 ++ uLE 8 n ++ (List.range n).map (fun i => (i + 2).toUInt8)
  let intents :=
    if undelegate then [0, 1] ++ commitType ++ uLE 4 0  -- commit: None, commit_and_undelegate: Some
    else [1] ++ commitType ++ [0]                       -- commit: Some, commit_and_undelegate: None
  uLE 4 11 ++ intents ++ [0, 0] ++ uLE 8 0

/-- Delegation program's undelegate callback: discriminator + Borsh `Vec<Vec<u8>>` seeds. -/
def callbackData (seeds : List (List UInt8)) : List UInt8 :=
  [196, 28, 41, 206, 48, 37, 51, 167] ++ uLE 4 seeds.length ++ seeds.flatMap borshBytes

/-! ### Golden vector checks -/

open Lean (Json)

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def unhex (s : String) : Option (List UInt8) :=
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | a :: b :: rest => do
      let hi ← hexDigit a
      let lo ← hexDigit b
      return (hi * 16 + lo).toUInt8 :: (← go rest)
    | [_] => none
  go s.toList

def field (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

def bytesField (j : Json) (k : String) : Option (List UInt8) := do
  unhex (← (← field j k).getStr?.toOption)

def seedsField (j : Json) : Option (List (List UInt8)) := do
  let arr ← (← field j "seeds").getArr?.toOption
  arr.toList.mapM fun s => do unhex (← s.getStr?.toOption)

/-- Every vector in `text` (a JSON array) satisfies `ok`; at least one vector exists. -/
def allVectors (text : String) (ok : Json → Option Bool) : Bool :=
  match Json.parse text with
  | .ok (.arr vs) => !vs.isEmpty && vs.all fun v => ok v == some true
  | _ => false

def checkDelegate (j : Json) : Option Bool := do
  let cfm ← (← field j "commit_frequency_ms").getNat?.toOption
  let validator ← match field j "validator" with
    | some .null | none => some none
    | some _ => (bytesField j "validator").filter (·.length == 32) |>.map some
  return delegateData cfm (← seedsField j) validator == (← bytesField j "data")

def checkIntent (j : Json) : Option Bool := do
  let n ← (← field j "accounts").getNat?.toOption
  let undelegate ← (← field j "undelegate").getBool?.toOption
  return intentData n undelegate == (← bytesField j "data")

def checkCallback (j : Json) : Option Bool := do
  return callbackData (← seedsField j) == (← bytesField j "data")

#guard allVectors (include_str "../vectors/delegate.json") checkDelegate
#guard allVectors (include_str "../vectors/intent_bundle.json") checkIntent
#guard allVectors (include_str "../vectors/undelegate_callback.json") checkCallback

-- The checker itself rejects a corrupted vector.
#guard !allVectors "[{\"accounts\": 1, \"undelegate\": false, \"data\": \"00\"}]" checkIntent
-- A malformed validator fails the check instead of reading as `None` (17 zero bytes = `None`).
#guard allVectors "[{\"commit_frequency_ms\": 0, \"seeds\": [], \"validator\": null, \"data\": \"0000000000000000000000000000000000\"}]" checkDelegate
#guard !allVectors "[{\"commit_frequency_ms\": 0, \"seeds\": [], \"validator\": \"zz\", \"data\": \"0000000000000000000000000000000000\"}]" checkDelegate

end MagicSVM.Wire
