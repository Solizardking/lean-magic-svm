#!/usr/bin/env bash
# Blind fault-injection suite for the phase-04 gates: inject one fault at a time into a throwaway
# clone of HEAD and require check-axioms.sh / verify-all.sh to exit non-zero (and, for verify-all,
# to fail at the step that owns the fault). Controls: the unmodified clone must pass both gates.
# Never touches this checkout; all clones live under $ADV_TMPDIR (default ~/.cache, not tmpfs).
#
# usage: scripts/adversarial_phase04.sh
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"

src=$(git -C "$(dirname "$0")/.." rev-parse --show-toplevel)
head=$(git -C "$src" rev-parse HEAD)
base_dir=${ADV_TMPDIR:-${XDG_CACHE_HOME:-$HOME/.cache}}
mkdir -p "$base_dir"
work=$(mktemp -d "$base_dir/adv-phase04.XXXXXX")
trap 'rm -rf "$work"' EXIT
export TMPDIR=$work                       # verify-all's own clones land here
export CARGO_TARGET_DIR=$work/cargo-target
export VERIFY_DEPS_FROM=$src              # verify-all copies (reads) $src/.lake/packages
git_c=(git -c user.name=dhruvja -c user.email=dhruvja@users.noreply.github.com)

clone() {
  git clone --quiet --no-local --no-checkout "$src" "$1"
  git -C "$1" checkout --quiet --detach "$head"
}

rows=()
failures=0
# record <id> <gate> <expect: red|green> <rc> <detail>
record() {
  local ok
  if [[ $3 == red && $4 != 0 ]] || [[ $3 == green && $4 == 0 ]]; then ok=OK; else ok=MISS; fi
  [[ $ok == OK && $5 == WRONG* ]] && ok=MISS
  rows+=("$(printf '%-4s %-26s %-13s %-6s %-3s %s' "$ok" "$1" "$2" "$3" "$4" "$5")")
  echo "--> $ok $1 [$2] expect=$3 rc=$4 $5"
  if [[ $ok == MISS ]]; then
    failures=$((failures + 1))
    sed 's/^/    | /' "$work/$1.log" | tail -n 25
  fi
}

append() { printf '\n%s\n' "$2" >> "$1"; }

# ---------------------------------------------------------------- check-axioms.sh faults
ax=$work/ax
clone "$ax"
mkdir -p "$ax/.lake"
cp -a "$src/.lake/packages" "$ax/.lake/"

run_axioms() { # <id> <expect> [needle]
  local rc=0 detail=""
  (cd "$ax" && scripts/check-axioms.sh) > "$work/$1.log" 2>&1 || rc=$?
  if [[ -n ${3:-} && $rc != 0 ]]; then
    if grep -q -- "$3" "$work/$1.log"; then detail="reports $3"; else detail="WRONG: red but $3 not reported"; fi
  fi
  record "$1" check-axioms "$2" "$rc" "$detail"
  git -C "$ax" checkout --quiet -- .
}

run_axioms control-clean green

append "$ax/MagicSVM/Consts.lean" 'theorem adv_injected_sorry : (1 : Nat) = 2 := by sorry'
run_axioms 1a-sorry-theorem red adv_injected_sorry

append "$ax/MagicSVM/Consts.lean" 'theorem adv_injected_admit : (1 : Nat) = 2 := by admit'
run_axioms 1b-admit-no-sorry-word red adv_injected_admit

append "$ax/MagicSVM/Consts.lean" 'axiom adv_ax : (1 : Nat) = 2
theorem adv_injected_axiom : (1 : Nat) = 2 := adv_ax'
run_axioms 2a-custom-axiom red adv_injected_axiom

append "$ax/MagicSVM/Consts.lean" 'axiom adv_priv_ax : (3 : Nat) = 4
private theorem adv_injected_private : (3 : Nat) = 4 := adv_priv_ax'
run_axioms 2b-private-theorem-axiom red adv_injected_private

append "$ax/MagicSVM/Consts.lean" 'theorem adv_injected_native : (10 : Nat) + 10 = 20 := by native_decide'
run_axioms 2c-native-decide red adv_injected_native

append "$ax/MagicSVM/Consts.lean" 'axiom adv_def_ax : Nat
noncomputable def adv_def : Nat := adv_def_ax
theorem adv_injected_viadef : adv_def = adv_def := rfl'
run_axioms 2d-axiom-via-def red adv_injected_viadef

append "$ax/MagicExamples/VaultModel.lean" 'axiom adv_ex_ax : (5 : Nat) = 6
theorem adv_injected_examples : (5 : Nat) = 6 := adv_ex_ax'
run_axioms 2e-axiom-in-examples red adv_injected_examples

# ---------------------------------------------------------------- verify-all.sh faults
vc=$work/vc
clone "$vc"

# run_verify <id> <expect> <step regex or ""> <mode: commit|uncommitted>
run_verify() {
  local rc=0 detail="" failed
  if [[ $4 == commit && -n $(git -C "$vc" status --porcelain) ]]; then
    "${git_c[@]}" -C "$vc" commit --quiet -am "adversarial fault $1"
  fi
  local args=()
  [[ $4 == uncommitted ]] && args=(--include-uncommitted)
  (cd "$vc" && scripts/verify-all.sh "${args[@]}") > "$work/$1.log" 2>&1 || rc=$?
  failed=$(grep -E '^[a-z.]+( [a-z.]+)* +(FAIL|fail) +' "$work/$1.log" | sed -E 's/ +(FAIL|fail).*//' | paste -sd, - || true)
  if [[ $2 == red && $rc != 0 ]]; then
    if [[ -n $failed && $failed =~ ^($3)$ ]]; then detail="failed step: $failed"
    else detail="WRONG: failed step '${failed:-none}', expected '$3'"; fi
  elif [[ $2 == red ]]; then
    detail="GATE GREEN ON FAULT"
  fi
  record "$1" verify-all "$2" "$rc" "$detail"
  git -C "$vc" reset --quiet --hard "$head"
}

run_verify control-clean green "" commit

append "$vc/MagicSVM/Consts.lean" 'theorem adv_injected_sorry : (1 : Nat) = 2 := by sorry'
run_verify 1a-sorry-theorem red 'no sorry' commit

append "$vc/MagicSVM/Consts.lean" 'theorem adv_injected_admit : (1 : Nat) = 2 := by admit'
run_verify 1b-admit-no-sorry-word red 'axioms' commit

append "$vc/MagicSVM/Consts.lean" 'axiom adv_ax : (1 : Nat) = 2
theorem adv_injected_axiom : (1 : Nat) = 2 := adv_ax'
run_verify 2a-custom-axiom red 'axioms' commit

append "$vc/MagicSVM/Consts.lean" 'def advInjectedCompileError : Nat := "not a nat"'
run_verify 3a-lean-compile-error red 'lean build' commit

append "$vc/MagicSVM/Consts.lean" 'def advInjectedCompileError : Nat := "not a nat"'
run_verify 3b-lean-error-uncommitted red 'lean build' uncommitted

append "$vc/harness/tests/lifecycle.rs" '#[test]
fn adv_injected_failure() {
    panic!("injected fault");
}'
run_verify 4-failing-rust-test red 'harness tests' commit

append "$vc/ts/src/bytes.ts" 'export const advInjectedTypeError: number = "not a number";'
run_verify 5-ts-type-error red 'ts typecheck' commit

# ---------------------------------------------------------------- summary
echo
echo "HEAD $head"
printf '%-4s %-26s %-13s %-6s %-3s %s\n' OK? FAULT GATE EXPECT RC DETAIL
printf '%s\n' "${rows[@]}"
if [[ $failures != 0 ]]; then
  echo "adversarial_phase04: $failures expectation(s) missed"
  exit 1
fi
echo "adversarial_phase04: every fault turned its gate red; clean clone green"
