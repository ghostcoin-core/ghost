#!/usr/bin/env bash
# Project the node selected by the project. The extended check also
# inspects both proof libraries and follows the witness through execution.
set -euo pipefail

cd "$(dirname "$0")/.."
case "$(lean --version)" in
  "Lean (version 4.24.0,"*) ;;
  *) echo "This check uses Lean 4.24.0." >&2; exit 1 ;;
esac
opening=false
if [[ ${1:-} == --openings ]]; then
  opening=true
  shift
fi
if (( $# > 2 )) || { ! "$opening" && (( $# > 1 )); } || { "$opening" && (( $# == 1 )); }; then
  echo "usage: $0 [node-dir] | --openings [node-dir pinned-proofs-dir]" >&2
  exit 2
fi

pin=$(<webapp/test/e2e/NODE_COMMIT)
[[ "$pin" =~ ^[0-9a-f]{40}$ ]] || { echo "Invalid node revision." >&2; exit 1; }
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
work=$(CDPATH='' cd -- "$work" && pwd -P)
verify=proofs/verification

extract() {
  local repo=$1 rev=$2 output=$3
  shift 3
  [[ "$rev" =~ ^[0-9a-f]{40}$ ]]
  mkdir "$output"
  git init --quiet --bare "$output.git"
  git -C "$output.git" fetch --quiet --depth 1 --no-tags \
    "https://github.com/ghostcoin-core/$repo.git" "$rev"
  test "$(git -C "$output.git" rev-parse FETCH_HEAD)" = "$rev"
  git -C "$output.git" archive "$rev" -- "$@" | tar -xf - -C "$output"
}

if (( $# > 0 )); then
  source_dir=$1
  library_dir=${2:-}
else
  source_dir="$work/node"
  extract ghost-node "$pin" "$source_dir" \
    core/ghostpriv/testdata/rp24_constants.json \
    core/ghostpriv/{commit,escrow,ghostpriv,reveal,verifier_cgo}.go \
    core/ghosttree/{depth_32,history,indexedset,lookup,lookupdigest,markerset,pages,restore,roots,tree}.go \
    core/{blockchain,state_processor,state_transition}.go core/rawdb/{accessors_ghosttree,schema}.go \
    core/state/{journal,statedb,state_object}.go \
    core/types/{tx_ghost_private,transaction,hashing,receipt,log}.go params/ghost/{treeaccounts,privaccounts,gaslimit}.go \
    consensus/randomx/consensus.go rlp/raw.go trie/{node,encoding,proof}.go \
    ghostverifier/{Cargo.toml,Cargo.lock,ghost_data.h,ghost_hold.h,ghost_proofs.h,src/lib.rs}
  if "$opening"; then
    library=$(python3 -B "$verify/stage-opening.py" --revision)
    extract ghost "$library" "$work/library" proofs/{Cargo.toml,Cargo.lock,keys,src}
    library_dir="$work/library/proofs"
  fi
fi

# Recompute the current envelope sizes and gas used by the node's own test.
python3 -B scripts/check_private_reveal_policies.py --constants > "$work/rp24.json"
cmp "$work/rp24.json" "$source_dir/core/ghostpriv/testdata/rp24_constants.json"

# Require the same file digests and revision in online and offline mode.
GO111MODULE=off GOPROXY=off GOTOOLCHAIN=local go run \
  "$verify"/project-{spend,wire,ledger,branch,journal,trie,deposit,frontier}.go \
  "$pin" "$source_dir" "$work/NodeWire.lean" "$work/RootStep.lean" "$work/ExecutionStep.lean" "$work/PositionStep.lean" "$work/FrontSelect.lean" > "$work/MarkerStep.lean"
cmp "$work/MarkerStep.lean" "$verify/MarkerStep.lean"
cmp "$work/NodeWire.lean" "$verify/NodeWire.lean"
cmp "$work/RootStep.lean" "$verify/RootStep.lean"
cmp "$work/ExecutionStep.lean" "$verify/ExecutionStep.lean"
cmp "$work/PositionStep.lean" "$verify/PositionStep.lean"

cmp "$work/FrontSelect.lean" "$verify/FrontSelect.lean"

if "$opening"; then
  python3 -B "$verify/check-openings.py" "$work" "$source_dir" "$library_dir"
  # Use the same branch model to check publication of root-index batches.
  mkdir "$work/rootbatch"
  cp "$work"/*.olean "$work/rootbatch/"
  python3 -B "$verify/rootbatch/check.py" "$work/rootbatch"
  # Link the wallet retry decision to the checked retained-opening bound.
  python3 -B "$verify/retry/project.py" "$work/retry"
  cp "$work"/*.olean "$work/retry/"
  python3 -B "$verify/retry/check.py" "$work/retry"
else
  cp "$verify/SpendOnce.lean" "$work"
  cd "$work"
  export LEAN_PATH="$work"
  lean -j1 -t0 -DwarningAsError=true -o MarkerStep.olean MarkerStep.lean
  lean -j1 -t0 -DwarningAsError=true -o SpendOnce.olean SpendOnce.lean | tee results
  for result in recordedOccupied recordedOnce accounting spendOnce alreadyUsed consumed releaseExcludesRevoke firstWins separateAccounts; do
    grep -Fxq "'Ghost.Spend.$result' depends on axioms: [propext, Quot.sound]" results
  done
  echo "Checked the pinned marker projection and one use per slot on a selected branch."
fi
