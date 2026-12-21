#!/usr/bin/env bash
# Compare isolated light-mode verification on fixed public inputs.
set -euo pipefail
cd "$(dirname "$0")/.."
pin=$(<webapp/test/e2e/NODE_COMMIT)
[[ "$pin" =~ ^[0-9a-f]{40}$ ]]
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
work=$(cd "$work" && pwd -P)
node="$work/node"
mkdir "$node"
if (( $# == 0 )); then
    source_repo="$work/src.git"
    git init --quiet --bare "$source_repo"
    git -C "$source_repo" fetch --quiet --no-tags --depth=1 https://github.com/ghostcoin-core/ghost-node.git "$pin"
    test "$(git -C "$source_repo" rev-parse FETCH_HEAD)" = "$pin"
elif (( $# == 1 )); then
    source_repo=$1
else
    echo "usage: $0 [local-node-repository]" >&2
    exit 2
fi
version=418f5497e60215fcd8a7cff2a16be835135833e5
grep -Fq "$version" docs/spec/08-randomx-seal.md
test "$(git -C "$source_repo" rev-parse "$pin:consensus/randomx/librandomx")" = b772403810635c7cd1038cdba10632177176a39a
git -C "$source_repo" archive "$pin" | tar xf - -C "$node"
source_dir="$node/consensus/randomx"
grep -Fq "$version" "$source_dir/librandomx/VENDORED.md"
export GHOST_SPEC_DIR="$PWD/docs/spec"
python3 - "$node" > "$work/overlay.json" <<'PY'
import json, pathlib, sys
folder = pathlib.Path(sys.argv[1]) / 'consensus/randomx'
tests = ('example_test.go', 'corpus_test.go')
overlay = {str(folder / ('ghost_' + t)): str(pathlib.Path('scripts/seal-parity', t).resolve()) for t in tests}
if any(pathlib.Path(dest).exists() for dest in overlay):
    raise SystemExit("overlay would replace an existing test")
print(json.dumps({"Replace": overlay}))
PY
export GHOST_SEAL_CASES="$work/cases"
export GHOST_KEY_FIXTURE="$PWD/webapp/scripts/verified-start.json"
(cd "$node" && CGO_ENABLED=1 go test -mod=readonly -overlay "$work/overlay.json" -v -count=1 \
    -run '^(TestSpecHeaderSeal|TestSealCorpus)$' ./consensus/randomx) | tee "$work/results"
grep -q '^--- PASS: TestSpecHeaderSeal ' "$work/results"
grep -q '^--- PASS: TestSealCorpus ' "$work/results"
rustc --edition=2024 -O scripts/seal-parity/compare.rs -o "$work/compare"
"$work/compare" "$GHOST_SEAL_CASES"
