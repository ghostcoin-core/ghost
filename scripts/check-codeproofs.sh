#!/usr/bin/env bash
# Reproduce the AST-extracted Rust/Go code proofs and Plonky3 evaluator bridge.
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

pin=$(<webapp/test/e2e/NODE_COMMIT)
[[ "$pin" =~ ^[0-9a-f]{40}$ ]]

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
work=$(cd "$work" && pwd -P)
node="$work/node"
mkdir "$node"

if (( $# == 0 )); then
  repo="$work/src.git"
  git init --quiet --bare "$repo"
  git -C "$repo" fetch --quiet --no-tags --depth=1 https://github.com/ghostcoin-core/ghost-node.git "$pin"
  test "$(git -C "$repo" rev-parse FETCH_HEAD)" = "$pin"
elif (( $# == 1 )); then
  repo=$1
else
  echo "usage: $0 [local-node-repository]" >&2
  exit 2
fi

git -C "$repo" archive "$pin" | tar xf - -C "$node"
export GOTOOLCHAIN=local

echo "== Checking proofs/verification/codeproofs =="
python3 -B proofs/verification/codeproofs/project.py "$node" "$work/codeproofs"
python3 -B proofs/verification/codeproofs/check.py "$work/codeproofs"

echo "Checked AST-extracted Rust, evaluator bridge, and Go code proofs against $pin."
