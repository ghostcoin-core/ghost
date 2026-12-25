#!/usr/bin/env bash
# Reproduce the protocol, consensus, network, PIR, client-crypto and FFI Lean proofs.
set -euo pipefail
cd "$(dirname "$0")/.."

case "$(lean --version)" in
  "Lean (version 4.24.0,"*) ;;
  *) echo "This check uses Lean 4.24.0." >&2; exit 1 ;;
esac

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

for pkg in txgate txpool randomx p2p miner pir activation rollback ffibounds; do
  echo "== Checking proofs/verification/$pkg =="
  verify="proofs/verification/$pkg"
  python3 -B "$verify/project.py" "$node" "$work/$pkg"
  python3 -B "$verify/check.py" "$work/$pkg"
done

echo "== Checking proofs/verification/clientcrypto =="
python3 -B proofs/verification/clientcrypto/project.py "$work/clientcrypto"
python3 -B proofs/verification/clientcrypto/check.py "$work/clientcrypto"

echo "Checked all 10 protocol verification packages against $pin."
