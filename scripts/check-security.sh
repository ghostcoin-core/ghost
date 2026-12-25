#!/usr/bin/env bash
# Reproduce the cryptographic reduction and STARK algebra/security-gate Lean proofs.
set -euo pipefail
cd "$(dirname "$0")/.."

case "$(lean --version)" in
  "Lean (version 4.24.0,"*) ;;
  *) echo "This check uses Lean 4.24.0." >&2; exit 1 ;;
esac

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
work=$(cd "$work" && pwd -P)

for pkg in security starkmath; do
  echo "== Checking proofs/verification/$pkg =="
  verify="proofs/verification/$pkg"
  python3 -B "$verify/project.py" "$work/$pkg"
  python3 -B "$verify/check.py" "$work/$pkg"
done

echo "Checked security reduction and STARK math verification packages."
