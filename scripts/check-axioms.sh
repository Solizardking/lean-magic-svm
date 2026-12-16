#!/usr/bin/env bash
# Axiom audit: every theorem in MagicSVM and MagicExamples may use only propext,
# Classical.choice and Quot.sound (no sorryAx, no native_decide). Builds the libraries first.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."
lake build MagicSVM MagicExamples
lake env lean scripts/CheckAxioms.lean
