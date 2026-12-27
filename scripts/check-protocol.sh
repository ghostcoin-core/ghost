#!/usr/bin/env bash
# Reproduce the protocol, block import, network, PIR, client and FFI Lean proofs.
set -euo pipefail
cd "$(dirname "$0")/.."

case "$(lean --version)" in
  "Lean (version 4.24.0,"*) ;;
  *) echo "This check uses Lean 4.24.0." >&2; exit 1 ;;
esac

suite=all
case ${1:-} in
  --protocol) suite=protocol; shift ;;
  --network) suite=network; shift ;;
  --vm) suite=vm; shift ;;
  --nested) suite=nested; shift ;;
  --journals) suite=journals; shift ;;
  --final) suite=final; shift ;;
  --clients) suite=clients; shift ;;
  --records) suite=records; shift ;;
  --coins) suite=coins; shift ;;
  --imports) suite=imports; shift ;;
  --execution) suite=execution; shift ;;
  --settlement) suite=settlement; shift ;;
  --archives) suite=archives; shift ;;
  --*) echo "Unknown protocol suite: $1" >&2; exit 2 ;;
esac
pin=$(<webapp/test/e2e/NODE_COMMIT)
[[ "$pin" =~ ^[0-9a-f]{40}$ ]]

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
work=$(cd "$work" && pwd -P)
if (( $# > 1 )); then
  echo "usage: $0 [--protocol | --network | --vm | --nested | --journals | --final | --clients | --records | --coins | --imports | --execution | --archives | --settlement] [local-node-repository]" >&2
  exit 2
fi

if [[ $suite != clients ]]; then
  node="$work/node"
  mkdir "$node"
  if (( $# == 0 )); then
    repo="$work/src.git"
    git init --quiet --bare "$repo"
    git -C "$repo" fetch --quiet --no-tags --depth=1 https://github.com/ghostcoin-core/ghost-node.git "$pin"
    test "$(git -C "$repo" rev-parse FETCH_HEAD)" = "$pin"
  else
    repo=$1
  fi
  git -C "$repo" archive "$pin" | tar xf - -C "$node"
fi
export GOTOOLCHAIN=local

check_package() {
  local pkg=$1 verify="proofs/verification/$1"
  echo "== Checking $verify =="
  python3 -B "$verify/project.py" "$node" "$work/$pkg"
  python3 -B "$verify/check.py" "$work/$pkg"
}

if [[ $suite == all || $suite == protocol || $suite == network ]]; then
  for pkg in txgate txpool randomx p2p miner pir ffibounds snapshotpages pagecommit historyframe tailread; do
    check_package "$pkg"
  done
  echo "Checked network and transaction processing against $pin."
fi

if [[ $suite == all || $suite == protocol || $suite == vm ]]; then
  # The memory proof imports the checked opcode table and access bounds.
  for pkg in activation rollback vmstack vmmemory vmcalls vmflow vmcreate; do
    check_package "$pkg"
  done
  echo "Checked fork activation, rollback and VM execution against $pin."
fi

# Nested calls rebuild the frame prerequisites on a standalone runner.
if [[ $suite == all || $suite == protocol || $suite == nested ]]; then
  check_package vmstateful
  check_package vmshared
  echo "Checked nested VM calls against $pin."
fi

# On separate runners, rebuild the frame proofs required by the journal.
if [[ $suite == all || $suite == protocol || $suite == journals ]]; then
  check_package vmrevisions
  check_package vmsiblings
  echo "Checked VM journal and sibling call history against $pin."
fi

# Public VM replay verifies the storage and journal boundary between messages.
if [[ $suite == all || $suite == protocol || $suite == final ]]; then
  check_package vmfinal
  echo "Checked public VM messages through state finalization against $pin."
fi

check_client() {
  local pkg=$1
  shift
  echo "== Checking proofs/verification/$pkg =="
  python3 -B "proofs/verification/$pkg/project.py" "$work/$pkg"
  python3 -B "proofs/verification/$pkg/check.py" "$work/$pkg" "$@"
}

if [[ $suite == all || $suite == protocol || $suite == clients ]]; then
  for pkg in clientcrypto receipttrie coinrecovery confirmation revealencoding coinadmission cachecut funding restoreplan headerparse headerstep datarecovery canonicaltrees streampaths; do
    check_client "$pkg"
  done
  echo "Checked the native client verification packages."
fi

# These checks replay data across the Rust client and the pinned Go node.
if [[ $suite == all || $suite == protocol || $suite == records ]]; then
  # Resolve the pinned test dependencies before the offline Go comparisons.
  (cd "$node" && go list -mod=readonly -deps -test ./core ./core/txpool >/dev/null)
  if [[ $suite == records ]]; then
    # The standalone job has a cold Go cache. Build the two independent
    # sets of prerequisites in their own package directories. Reap both
    # workers even on failure, before the temporary tree is removed.
    (check_package commitbody; check_client headerparse) &
    body_pid=$!
    (check_package receiptread; check_client revealencoding; check_client datarecovery) &
    receipt_pid=$!
    failed=0
    wait "$body_pid" || failed=1
    wait "$receipt_pid" || failed=1
    if (( failed )); then
      echo "Record prerequisites failed." >&2
      exit 1
    fi
  else
    # The full replay already built the native recovery and parser objects.
    check_package commitbody
    check_package receiptread
  fi
  check_client datavisitor
  check_client dataadmission
  echo "Checked cross-language records against $pin."
fi

if [[ $suite == all || $suite == protocol || $suite == coins ]]; then
  # A standalone coin replay needs the receipt reader and the same checked
  # native client objects that a full run produced earlier.
  if [[ $suite == coins ]]; then
    (cd "$node" && go list -mod=readonly -deps -test ./core >/dev/null)
    check_package receiptread
    check_client coinrecovery
    check_client revealencoding
    check_client coinadmission
  fi
  check_client coinvisitor
  echo "Checked native coin payments from raw receipts against $pin."
fi

# Both payment classes use the same parser and fee calculations. The full
# run already has all checked parents. Each split job checks its own rows.
case $suite in
  all|protocol) check_client admissionfees ;;
  coins) check_client headerparse; check_client admissionfees coin ;;
  records) check_client admissionfees data ;;
esac

if [[ $suite == all || $suite == imports || $suite == execution ]]; then
  # The composed import proof uses the objects freshly checked above it.
  for pkg in processor validation iteration publication importer history markersearch storage routing blockgas receiptfields ancestors forkchoice headpublication reorganization; do
    check_package "$pkg"
  done
  echo "Checked block execution and canonical publication against $pin."
fi

if [[ $suite == all || $suite == imports || $suite == archives ]]; then
  # Archive replay consumes the freshly checked receipt importer.
  for pkg in receiptimport eracodec eraarchive sortedwitness historyrecords; do
    check_package "$pkg"
  done
  # Execution and archives share the checked storage decoder in a full run.
  if [[ $suite == archives ]]; then
    check_package receiptfields
  fi
  check_package historycallback
  check_package freezerrange
  echo "Checked receipt import and historical archives against $pin."
fi

if [[ $suite == all || $suite == imports || $suite == settlement ]]; then
  check_package blocksettlement
  check_package bindingflow
  check_package privatesettlement
  check_package dataflow
  echo "Checked coin and data settlement, grouped transfers and canonical replacement against $pin."
fi
