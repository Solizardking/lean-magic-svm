#!/usr/bin/env bash
# Verify lean-magic-svm from a clean clone of HEAD: Lean build, certified compile of both
# examples, the LiteSVM harness, the TS client, no `sorry`, and the axiom audit.
# Stops at the first failing step, prints a summary table and exits non-zero on any failure.
#
# usage: scripts/verify-all.sh [--include-uncommitted] [--keep]
#   --include-uncommitted  apply `git diff HEAD` (tracked files only) on top of the clone
#   --keep                 keep the clone instead of deleting it
# env:
#   VERIFY_DEPS_FROM=<repo>  copy <repo>/.lake/packages into the clone instead of fetching and
#                            building lean-svm from scratch (Lake still checks the pinned revs)
#   CARGO_TARGET_DIR         honored by cargo as usual (reuse a warm target dir)
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
root=$(git -C "$(dirname "$0")/.." rev-parse --show-toplevel)
include_uncommitted=0
keep=0
for arg in "$@"; do
  case $arg in
    --include-uncommitted) include_uncommitted=1 ;;
    --keep) keep=1 ;;
    *) echo "usage: $0 [--include-uncommitted] [--keep]" >&2; exit 2 ;;
  esac
done

work=$(mktemp -d "${TMPDIR:-/tmp}/lean-magic-svm-verify.XXXXXX")
cleanup() { if [[ $keep == 0 ]]; then rm -rf "$work"; else echo "clone kept at $work/repo"; fi; }
trap cleanup EXIT

sha=$(git -C "$root" rev-parse HEAD)
git clone --quiet --no-local --no-checkout "$root" "$work/repo"
git -C "$work/repo" fetch --quiet "$root" HEAD   # also works for a detached HEAD (CI merge refs)
git -C "$work/repo" checkout --quiet --detach FETCH_HEAD
if [[ $include_uncommitted == 1 ]]; then
  git -C "$root" diff --binary HEAD > "$work/uncommitted.patch"
  if [[ -s $work/uncommitted.patch ]]; then git -C "$work/repo" apply "$work/uncommitted.patch"; fi
elif [[ -n $(git -C "$root" status --porcelain --untracked-files=no) ]]; then
  echo "warning: uncommitted changes are NOT verified (pass --include-uncommitted)" >&2
fi
if [[ -n ${VERIFY_DEPS_FROM:-} ]]; then
  mkdir -p "$work/repo/.lake"
  cp -a "$VERIFY_DEPS_FROM/.lake/packages" "$work/repo/.lake/"
fi
cd "$work/repo"

names=()
results=()
times=()
failed=0
step() {
  local name=$1
  shift
  names+=("$name")
  if [[ $failed == 1 ]]; then results+=(skipped); times+=(-); return; fi
  echo
  echo "==> $name: $*"
  local start=$SECONDS
  if "$@"; then results+=(pass); else results+=(FAIL); failed=1; fi
  times+=("$((SECONDS - start))s")
}

step "lean build"       lake build MagicSVM MagicExamples
step "counter.so"       lake exe magic-build MagicExamples.Counter MagicExamples.Counter.entrypoint build/counter.so --require-certified
step "vault.so"         lake exe magic-build MagicExamples.Vault MagicExamples.Vault.entrypoint build/vault.so --require-certified
step "harness tests"    cargo test --manifest-path harness/Cargo.toml
step "ts install"       pnpm -C ts install --frozen-lockfile
step "ts typecheck"     pnpm -C ts typecheck
step "ts test"          pnpm -C ts test
step "no sorry"         bash -c '! grep -rn sorry MagicSVM MagicExamples'
step "axioms"           scripts/check-axioms.sh

echo
echo "lean-magic-svm $sha$([[ $include_uncommitted == 1 ]] && echo ' + uncommitted')"
echo "lean-svm $(grep -o '"rev": "[0-9a-f]*"' lake-manifest.json | head -1 | cut -d'"' -f4)"
printf '%-16s %-8s %s\n' STEP RESULT TIME
for i in "${!names[@]}"; do printf '%-16s %-8s %s\n' "${names[$i]}" "${results[$i]}" "${times[$i]}"; done
for so in build/counter.so build/vault.so; do
  if [[ -f $so ]]; then sha256sum "$so"; fi
done
if [[ $failed == 1 ]]; then echo "verify-all: FAILED"; exit 1; fi
echo "verify-all: all steps passed"
