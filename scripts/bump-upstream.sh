#!/usr/bin/env bash
# Re-pin lean-svm to <sha> (full 40-hex commit), update lake-manifest.json, then run
# verify-all.sh on a clean clone with these uncommitted changes applied. Does not commit;
# review `git diff` and commit only if every step passed.
#
# usage: scripts/bump-upstream.sh <sha>
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."

sha=${1:-}
if [[ ! $sha =~ ^[0-9a-f]{40}$ ]]; then
  echo "usage: $0 <full 40-hex lean-svm commit sha>" >&2
  exit 2
fi

sed -i.bak -E "/^name = \"lean-svm\"/,/^rev = / s/^rev = \"[0-9a-f]+\"/rev = \"$sha\"/" lakefile.toml
rm -f lakefile.toml.bak
grep -q "rev = \"$sha\"" lakefile.toml || { echo "failed to pin lean-svm in lakefile.toml" >&2; exit 1; }
lake update lean-svm

upstream_toolchain=$(cat .lake/packages/lean-svm/lean-toolchain)
if [[ $upstream_toolchain != "$(cat lean-toolchain)" ]]; then
  echo "warning: lean-svm now uses $upstream_toolchain; lean-toolchain says $(cat lean-toolchain)" >&2
fi

git --no-pager diff --stat
scripts/verify-all.sh --include-uncommitted
