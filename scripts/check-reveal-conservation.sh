#!/usr/bin/env bash
# Check the projection from the Rust evaluator, then the arithmetic in Lean.
set -euo pipefail

cd "$(dirname "$0")/.."
case "$(lean --version)" in
  "Lean (version 4.24.0,"*) ;;
  *) echo "This check uses Lean 4.24.0." >&2; exit 1 ;;
esac

# Use a clean build to avoid reusing a test binary or Lean module from a
# different checkout. Do not let an empty Cargo filter count as success.
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
work=$(CDPATH='' cd -- "$work" && pwd -P)
check=air::amount_check::ordinary_amount_constraints_match_the_checked_equations
CARGO_TARGET_DIR="$work/cargo" cargo test --locked --release --manifest-path proofs/Cargo.toml \
  --lib -- --exact "$check" --test-threads=1 | tee "$work/test.log"
grep -Fxq "test $check ... ok" "$work/test.log"

cd proofs/verification
export LEAN_PATH="$work"
for file in FieldLaw RevealEquations Conservation; do
  lean -j1 -t0 -DmaxRecDepth=8192 -DwarningAsError=true -o "$work/$file.olean" "$file.lean" | tee "$work/$file.log"
done
grep -Fxq "'Ghost.amountBytes' depends on axioms: [propext, Quot.sound]" "$work/Conservation.log"
for result in conservation sequenceConservation emptyCannotPay; do
  grep -Fxq "'Ghost.$result' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/Conservation.log"
done
echo "Checked the ordinary v2 amount equations and conservation of one balance."
