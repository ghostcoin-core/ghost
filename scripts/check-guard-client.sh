#!/usr/bin/env bash
# Pass a real wallet action through the node's release checker and Guard
# runtime. All state and the overlay are temporary. No process listens on
# the network and neither project checkout is modified.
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
git -C "$source_repo" archive "$pin" | tar xf - -C "$node"
target=${CARGO_TARGET_DIR:-"$PWD/client/target"}
mkdir -p "$target"
target=$(cd "$target" && pwd -P)
cargo build --locked --release --manifest-path "$node/ghostverifier/Cargo.toml" --target-dir "$target"
export CGO_ENABLED=1 CGO_LDFLAGS="-L$target/release"
export GHOST_WALLET_ACTION="$work/guard-action"
export GHOST_SLOT_RESULT="$work/guard-slot"
cargo test --locked --release --manifest-path client/Cargo.toml --test guard_node --target-dir "$target" -- --exact cancel_node_slot
test -s "$GHOST_WALLET_ACTION"
python3 - "$node" > "$work/overlay.json" <<'PY'
import json, pathlib, sys
path = pathlib.Path
destination = path(sys.argv[1]) / "core/vm/guard_client_test.go"
if destination.exists():
    raise SystemExit("node overlay destination already exists")
print(json.dumps({"Replace": {str(destination): str(path("scripts/guard_node_test.go").resolve())}}))
PY
(
    cd "$node"
    go test -mod=readonly -count=1 -tags ghostrelease -overlay "$work/overlay.json" \
        -v -run '^TestClientGuardWire$' ./core/vm
) | tee "$work/node.log"
grep -Fq -- '--- PASS: TestClientGuardWire (' "$work/node.log"
cmp client/tests/fixtures/guard_slot.hex "$GHOST_SLOT_RESULT"
echo "Client and node $pin agree on the slot, proof, cancellation and replacement coin."
