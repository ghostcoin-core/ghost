#!/usr/bin/env bash
# Reproduce the full ledger checks by default. CI can split the independent suites.
set -euo pipefail
cd "$(dirname "$0")/.."
case "$(lean --version)" in
  "Lean (version 4.24.0,"*) ;;
  *) echo "This check uses Lean 4.24.0." >&2; exit 1 ;;
esac
suite=all
case ${1:-} in
    --accounts) suite=accounts; shift ;;
    --views) suite=views; shift ;;
    --*) echo "Unknown ledger suite: $1" >&2; exit 2 ;;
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
    echo "usage: $0 [--accounts | --views] [local-node-repository]" >&2
    exit 2
fi
git -C "$repo" archive "$pin" | tar xf - -C "$node"
export GOTOOLCHAIN=local

# Keep reward, policy, supply and settlement checks together. The latter
# import objects compiled earlier in this same directory.
if [[ $suite != views ]]; then
    # Reward arithmetic uses the same launch profiles and finalization code.
    emission="$work/emission"
    verify=proofs/verification/emission
    mkdir "$emission"
    GO111MODULE=off go run "$verify/project.go" "$node" > "$emission/Recipe.lean"
    cmp "$verify/Recipe.lean" "$emission/Recipe.lean"
    python3 - "$node" "$PWD/$verify" > "$emission/overlay.json" <<'PY'
from pathlib import Path
import json,sys
src=Path(sys.argv[2])/"record_test.go"
dst=Path(sys.argv[1])/"consensus/ghostrules/emission_record_test.go"
if dst.exists():
    raise SystemExit("emission overlay already present")
print(json.dumps({"Replace":{str(dst):str(src)}}))
PY
    (
        cd "$node"
        GHOST_REWARDS_RECORD="$emission/Observed.lean" go test -mod=readonly -count=1 -overlay "$emission/overlay.json" \
            -v -run '^Test(RecordRewards|RewardVectors|RewardNonIncreasingAroundTail)$' ./consensus/ghostrules
    ) | tee "$emission/rewards.log"
    for test in RecordRewards RewardVectors RewardNonIncreasingAroundTail; do
        grep -Fq -- "--- PASS: Test$test (" "$emission/rewards.log"
    done
    cmp "$verify/Observed.lean" "$emission/Observed.lean"
    python3 -B "$verify/check.py" "$emission"

    verify=proofs/verification/policy
    GO111MODULE=off go run "$verify/project.go" "$node" > "$work/Projected.lean"
    cmp "$verify/Projected.lean" "$work/Projected.lean"
    python3 - "$node" "$PWD/proofs/verification/policy" > "$work/overlay.json" <<'PY'
from pathlib import Path
import json,sys
src=Path(sys.argv[2])/"record_test.go"
dst=Path(sys.argv[1])/"core/ghostpriv/escrow_ledger_record_test.go"
if dst.exists():
    raise SystemExit("ledger overlay already present")
print(json.dumps({"Replace":{str(dst):str(src)}}))
PY
    (
        cd "$node"
        GHOST_LEDGER_RECORD="$work/Recorded.lean" go test -mod=readonly -count=1 -overlay "$work/overlay.json" \
            -v -run '^TestRecordedLedger$' ./core/ghostpriv
    ) | tee "$work/ledger.log"
    grep -Fq -- '--- PASS: TestRecordedLedger (' "$work/ledger.log"
    cmp "$verify/Recorded.lean" "$work/Recorded.lean"
    python3 -B "$verify/check.py" "$work"

    # Join the ordinary, escrow and issuance models on the same retained branch.
    supply="$work/supply"
    verify=proofs/verification/chain
    mkdir "$supply"
    GO111MODULE=off go run "$verify/project.go" "$node"
    python3 - "$node" "$PWD/$verify" > "$supply/overlay.json" <<'PY'
from pathlib import Path
import json,sys
src=Path(sys.argv[2])/"record_test.go"
dst=Path(sys.argv[1])/"core/ghostpriv/supply_record_test.go"
if dst.exists():
    raise SystemExit("supply overlay already present")
print(json.dumps({"Replace":{str(dst):str(src)}}))
PY
    (
        cd "$node"
        GHOST_SUPPLY_RECORD="$supply/RetainedRows.lean" go test -mod=readonly -count=1 -overlay "$supply/overlay.json" \
            -v -run '^TestRetainedSupply$' ./core/ghostpriv
    ) | tee "$supply/supply.log"
    grep -Fq -- '--- PASS: TestRetainedSupply (' "$supply/supply.log"
    cmp "$verify/RetainedRows.lean" "$supply/RetainedRows.lean"
    cp "$work"/{Slot,Projected,Invariant,Transition,History,Storage,Action,Ledger,Population}.olean "$supply/"
    cp "$emission"/{Recipe,Rewards,Bounds,Rounding,Monotone,Halving,Order,Supply,MachineReward}.olean "$supply/"
    python3 -B "$verify/check.py" "$supply"

    # Relate the three stored counters to this same retained supply.
    verify=proofs/verification/totalwords
    python3 -B "$verify/project.py" "$node" "$work/totalwords"
    cp "$supply"/*.olean "$work/totalwords/"
    python3 -B "$verify/check.py" "$work/totalwords"

    # Reuse the checked ledger for account purchases, refunds and fee postings.
    verify=proofs/verification/gasfees
    python3 -B "$verify/project.py" "$node" "$work/gasfees"
    cp "$supply"/*.olean "$work/gasfees/"
    python3 -B "$verify/check.py" "$work/gasfees"

    # Follow the same fee computation through snapshots and account writes.
    verify=proofs/verification/accountjournal
    python3 -B "$verify/project.py" "$node" "$work/accountjournal"
    python3 -B "$verify/check.py" "$work/accountjournal"

    # Replay the ordered postings against both checked stores from this run.
    verify=proofs/verification/valueflow
    python3 -B "$verify/project.py" "$node" "$work/valueflow"
    python3 -B "$verify/check.py" "$work/valueflow"

    # Tie the receipt budget to the exact intrinsic charge for decoded inputs.
    verify=proofs/verification/intrinsic
    python3 -B "$verify/project.py" "$node" "$work/intrinsic"
    python3 -B "$verify/check.py" "$work/intrinsic"

    # Refine the same retained supply into outstanding coin and data amounts.
    stock="$work/stock"
    verify=proofs/verification/stock
    python3 -B "$verify/project.py" "$node" "$stock"
    cp "$supply"/*.olean "$stock/"
    python3 -B "$verify/check.py" "$stock"

    # Bundle gas and fee checks use the same archived node.
    bundle="$work/bundle"
    verify=proofs/verification/bundle
    mkdir "$bundle"
    GO111MODULE=off go run "$verify/project.go" "$node" > "$bundle/Schedule.lean"
    cmp "$verify/Schedule.lean" "$bundle/Schedule.lean"
    python3 - "$node" "$PWD/$verify" > "$bundle/overlay.json" <<'PY'
from pathlib import Path
import json,sys
src=Path(sys.argv[2])/"record_test.go"
dst=Path(sys.argv[1])/"core/ghostpriv/bundle_ledger_record_test.go"
if dst.exists():
    raise SystemExit("bundle overlay already present")
print(json.dumps({"Replace":{str(dst):str(src)}}))
PY
    (
        cd "$node"
        GHOST_BUNDLE_RECORD="$bundle/Observed.lean" go test -mod=readonly -count=1 -overlay "$bundle/overlay.json" \
            -v -run '^Test(RecordBundleFees|BundleLocalBurnCoverage|CoverRuleKnownAnswers)$' ./core/ghostpriv
    ) | tee "$bundle/bundle.log"
    for test in RecordBundleFees BundleLocalBurnCoverage CoverRuleKnownAnswers; do
        grep -Fq -- "--- PASS: Test$test (" "$bundle/bundle.log"
    done
    cmp "$verify/Observed.lean" "$bundle/Observed.lean"
    python3 -B "$verify/check.py" "$bundle"

    # Recheck the wallet and node quotes on the same linked headers.
    quotes="$work/quotes"
    verify=proofs/verification/quotes
    python3 -B "$verify/project.py" "$node" "$quotes"
    cp "$bundle"/{Schedule,Window,Fees,Match}.olean "$quotes/"
    python3 -B "$verify/check.py" "$quotes"

    # One retained history shares the ordinary, bundle and policy checks.
    mixed="$work/mixed"
    verify=proofs/verification/mixed
    python3 -B "$verify/project.py" "$node" "$mixed"
    cp "$work"/{Slot,Projected,Invariant,Transition,History,Storage,Action}.olean "$mixed/"
    cp "$bundle"/{Schedule,Reserve,Window,Fees,Match,Outcomes,Scan,Decision}.olean "$mixed/"
    python3 -B "$verify/check.py" "$mixed"

    # Execute the frozen Guard against the checked escrow transitions.
    verify=proofs/verification/guard
    mkdir "$work/guard"
    cp "$work"/{Slot,Projected,Invariant,Transition,History}.olean "$work/guard/"
    GO111MODULE=off go run "$verify/project.go" "$node" > "$work/guard/Runtime.lean"
    cmp "$verify/Runtime.lean" "$work/guard/Runtime.lean"
    (
        cd "$node"
        go test -mod=readonly -count=1 -v -run '^TestGuard' ./core/vm
    ) | tee "$work/guard.log"
    for test in ConstantsMatchFactory UsesOnlyAllowedOpcodes RP25ReleaseFloors RP25ReleasePaysAfterFloors \
        RP25ReleaseRefusesDirtyInstr RP26CancelRecommits RP26ReleaseAfterCancelFails CancelAfterReleaseFails \
        CancelNeedsAction CancelDebitEqualsRemaining; do
        grep -Fq -- "--- PASS: TestGuard$test (" "$work/guard.log"
    done
    python3 -B "$verify/check.py" "$work/guard"

    # Replay the gas trace with the same checked runtime and program.
    verify=proofs/verification/meter
    python3 -B "$verify/project.py" "$node" "$work/meter"
    python3 -B "$verify/check.py" "$work/meter"
fi
if [[ $suite == accounts ]]; then
    exit 0
fi

# Compare the numbered installer decisions with the selected node.
updates="$work/updates"
verify=proofs/verification/updates
python3 -B "$verify/project.py" "$node" "$updates"
python3 -B "$verify/check.py" "$updates"

# Compare the exact decimal and byte encodings across the browser and client.
units="$work/units"
verify=proofs/verification/units
python3 -B "$verify/project.py" "$units"
python3 -B "$verify/check.py" "$units"

# Verify ordered public-root entries and the two registration views.
verify=proofs/verification/registry
python3 -B "$verify/project.py" "$node" "$work/registry"
python3 -B "$verify/check.py" "$work/registry"

# Rebuild the assignment inventory and exercise nested VM storage.
writes="$work/writes"
verify=proofs/verification/writes
python3 -B "$verify/project.py" "$node" "$writes"
python3 -B "$verify/check.py" "$writes"

# Compare finalization, copied origins and path history with the same state implementation.
for pkg in statefinal statecopy pathrecovery recoveryroundtrip; do
    verify="proofs/verification/$pkg"
    python3 -B "$verify/project.py" "$node" "$work/$pkg"
    python3 -B "$verify/check.py" "$work/$pkg"
done

# Header arithmetic and its saturation boundaries use the same consensus profiles.
clock="$work/clock"
verify=proofs/verification/clock
mkdir "$clock"
python3 - "$node" "$PWD/$verify" > "$clock/overlay.json" <<'PY'
from pathlib import Path
import json,sys
src=Path(sys.argv[2])/"record_test.go"
dst=Path(sys.argv[1])/"consensus/ghostrules/header_arithmetic_record_test.go"
if dst.exists():
    raise SystemExit("header arithmetic overlay already present")
print(json.dumps({"Replace":{str(dst):str(src)}}))
PY
(
    cd "$node"
    GHOST_HEADER_ARITHMETIC="$clock/actual.txt" go test -mod=readonly -count=1 -overlay "$clock/overlay.json" \
        -v -run '^Test(RecordHeaderArithmetic|ASERTVectors|ASERTAnchorConstants|ASERTHeightZero|ASERTFloorSemantics|TimestampRule)$' ./consensus/ghostrules
) | tee "$clock/go.log"
for test in RecordHeaderArithmetic ASERTVectors ASERTAnchorConstants ASERTHeightZero ASERTFloorSemantics TimestampRule; do
    grep -Fq -- "--- PASS: Test$test (" "$clock/go.log"
done
python3 -B "$verify/project.py" "$node" "$clock"
python3 -B "$verify/check.py" "$clock"

# The branch model uses the checked arithmetic above and the Rust test table.
best="$work/best"
verify=proofs/verification/best
mkdir "$best"
cp "$clock"/*.olean "$best/"
python3 -B "$verify/project.py" > "$best/Replacements.lean"
cmp "$verify/Replacements.lean" "$best/Replacements.lean"
python3 -B "$verify/check.py" "$best"

# Project the header tags and width and check the peak stack and paths.
range="$work/range"
verify=proofs/verification/range
mkdir "$range"
python3 -B "$verify/project.py" > "$range/RangeTags.lean"
cmp "$verify/RangeTags.lean" "$range/RangeTags.lean"
python3 -B "$verify/check.py" "$range"

# Compare both Go encoders with the frames consumed by the opening check.
python3 -B proofs/verification/rootwire/project.py "$node" "$work/root-frames"
python3 -B proofs/verification/bundlelink/project.py "$node" "$work/grouped-rows"

# Compare wallet authorization and single submission with the browser path.
consent="$work/consent"
verify=proofs/verification/consent
python3 -B "$verify/project.py" "$consent"
python3 -B "$verify/check.py" "$consent"

# Compare the public payment policy with the browser's own integer checks.
witness="$work/witness"
verify=proofs/verification/witness
mkdir "$witness"
cp "$best"/*.olean "$witness/"
node "$verify/project.mjs" > "$witness/WebPolicy.lean"
cmp "$verify/WebPolicy.lean" "$witness/WebPolicy.lean"
python3 -B "$verify/check.py" "$witness"

# Compare root-index publication across all ordered pairs of selected tips.
python3 -B proofs/verification/rootbatch/project.py "$node" "$work/rootbatch"

# Reproduce marker rows for the ordered traversal in the opening check.
python3 -B proofs/verification/links/project.py "$node" "$work/links"

# Rebuild the wallet's lookup roots and all first, member and absence witnesses.
python3 -B proofs/verification/lookup/project.py "$node" "$work/lookup"

# Check arithmetic on public, fixed restore fixtures in the same node snapshot.
restore="$work/restore"
verify=proofs/verification/restore
python3 -B "$verify/project.py" "$node" "$restore"
python3 -B "$verify/check.py" "$restore"

# Check the bounded history reads and the decision to admit a snapshot.
quota="$work/quota"
verify=proofs/verification/quota
python3 -B "$verify/project.py" "$node" "$quota"
python3 -B "$verify/check.py" "$quota"
