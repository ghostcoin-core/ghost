#!/usr/bin/env bash
# Read the pinned node's marker rules as data, then check the branch theorem.
set -euo pipefail

cd "$(dirname "$0")/.."
case "$(lean --version)" in
  "Lean (version 4.24.0,"*) ;;
  *) echo "This check uses Lean 4.24.0." >&2; exit 1 ;;
esac

pin=$(<webapp/test/e2e/NODE_COMMIT)
[[ "$pin" =~ ^[0-9a-f]{40}$ ]] || { echo "Invalid node revision." >&2; exit 1; }
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
if (( $# == 1 )); then
  source_dir=$1
elif (( $# == 0 )); then
  source_dir="$work/source"
  mkdir "$source_dir"
  git init --quiet --bare "$work/repository"
  git -C "$work/repository" fetch --quiet --depth 1 --no-tags \
    https://github.com/ghostcoin-core/ghost-node.git "$pin"
  test "$(git -C "$work/repository" rev-parse FETCH_HEAD)" = "$pin"
  git -C "$work/repository" archive "$pin" -- \
    core/ghostpriv/testdata/rp24_constants.json \
    core/ghostpriv/reveal.go core/ghosttree/tree.go \
    core/ghosttree/markerset.go params/ghost/treeaccounts.go |
    tar -xf - -C "$source_dir"
else
  echo "Supply at most one local directory of node sources." >&2
  exit 1
fi

# Recompute the current envelope sizes and gas used by the node's own test.
python3 -B scripts/check_private_reveal_policies.py --constants > "$work/rp24.json"
cmp "$work/rp24.json" "$source_dir/core/ghostpriv/testdata/rp24_constants.json"

# The same file digests and revision are required in online and offline mode.
GO111MODULE=off GOPROXY=off GOTOOLCHAIN=local go run proofs/verification/project-spend.go \
  "$pin" "$source_dir" > "$work/MarkerStep.lean"
cmp "$work/MarkerStep.lean" proofs/verification/MarkerStep.lean
cp proofs/verification/SpendOnce.lean "$work"
cd "$work"
export LEAN_PATH="$work"
lean -j1 -DwarningAsError=true -o MarkerStep.olean MarkerStep.lean
lean -j1 -DwarningAsError=true -o SpendOnce.olean SpendOnce.lean | tee results
for result in recordedOnce accounting spendOnce alreadyUsed consumed releaseExcludesRevoke firstWins separateAccounts; do
  grep -Fxq "'Ghost.Spend.$result' depends on axioms: [propext, Quot.sound]" results
done
echo "Checked the pinned marker projection and one use per slot on a selected branch."
