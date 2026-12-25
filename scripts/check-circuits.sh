#!/usr/bin/env bash
# Reproduce the full-circuit symbolic AIR export and Lean soundness/completeness proofs.
set -euo pipefail
cd "$(dirname "$0")/.."

case "$(lean --version)" in
  "Lean (version 4.24.0,"*) ;;
  *) echo "This check uses Lean 4.24.0." >&2; exit 1 ;;
esac

export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-1.99.1}"
if [ -z "${RUSTUP_HOME:-}" ] && [ -d /usr/local/rustup ]; then
  export RUSTUP_HOME=/usr/local/rustup
fi

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
work=$(cd "$work" && pwd -P)

echo "== Checking proofs/verification/circuits =="
python3 -B proofs/verification/circuits/check.py "$work/circuits"

echo "Checked full-circuit AIR soundness and completeness proofs across all 7 statements, Poseidon2, and ML-DSA-44."
