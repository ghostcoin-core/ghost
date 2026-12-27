#!/usr/bin/env bash
# Reproduce every Lean formal verification suite, the coverage/zero-sorry
# matrix check, and the production root-key digest checks in one command.
#
# Usage:
#   scripts/verify-release.sh
#   scripts/verify-release.sh <local-node-repo> <pinned-proofs-dir>
set -euo pipefail

usage() {
  cat >&2 <<'EOF'
usage: scripts/verify-release.sh [<local-node-repo> <pinned-proofs-dir>]

Run all Lean formal verification suites, the coverage and zero-sorry audit,
and the production root-key digest and CI-gate checks.

  (no arguments)                 Fetch the pinned ghost-node and proof-library
                                 revisions once over HTTPS and verify them.
  <local-node-repo>              Path to a local ghost-node git repository
                                 containing the revision in webapp/test/e2e/NODE_COMMIT.
  <pinned-proofs-dir>            Path to the pinned ghost proofs/ directory at
                                 the revision printed by
                                 `python3 -B proofs/verification/stage-opening.py --revision`.
EOF
}

resolve_dir() {
  local raw=$1
  if [ ! -d "$raw" ]; then
    echo "verify-release: directory does not exist: $raw" >&2
    exit 1
  fi
  (CDPATH='' cd -- "$raw" && pwd -P)
}

if (( $# == 1 )) && { [ "$1" = "-h" ] || [ "$1" = "--help" ]; }; then
  usage
  exit 0
fi

offline=false
node_repo=""
library_dir=""
if (( $# == 0 )); then
  offline=false
elif (( $# == 2 )); then
  offline=true
  node_repo=$(resolve_dir "$1")
  library_dir=$(resolve_dir "$2")
else
  usage
  exit 2
fi

repo_root=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
cd "$repo_root"

need_tool() {
  if ! command -v "$1" >/dev/null 2>&1; then
    echo "verify-release: required tool not found on PATH: $1" >&2
    exit 1
  fi
}

for tool in lean python3 git go cargo node jq tar awk cmp; do
  need_tool "$tool"
done

case "$(lean --version)" in
  "Lean (version 4.24.0,"*) ;;
  *)
    echo "verify-release: Lean 4.24.0 is required (found: $(lean --version))" >&2
    exit 1
    ;;
esac

export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-1.99.1}"
if [ -z "${RUSTUP_HOME:-}" ] && [ -d /usr/local/rustup ]; then
  export RUSTUP_HOME=/usr/local/rustup
fi
export GOTOOLCHAIN=local

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
work=$(CDPATH='' cd -- "$work" && pwd -P)

# Resolve the source once, before reading either pin or running a suite.
# A clean checkout is never read again after the export.
ghost_rev=$(scripts/stage-release-source.sh "$work/source")
if [[ -d "$work/source" ]]; then
  repo_root="$work/source"
  cd "$repo_root"
fi
echo "== Verification source: $ghost_rev =="

pin=$(<webapp/test/e2e/NODE_COMMIT)
if [[ ! "$pin" =~ ^[0-9a-f]{40}$ ]]; then
  echo "verify-release: invalid revision in webapp/test/e2e/NODE_COMMIT: $pin" >&2
  exit 1
fi

library_rev=$(python3 -B proofs/verification/stage-opening.py --revision)
if [[ ! "$library_rev" =~ ^[0-9a-f]{40}$ ]]; then
  echo "verify-release: invalid pinned proof-library revision: $library_rev" >&2
  exit 1
fi

node_dir="$work/node"
mkdir "$node_dir"

if "$offline"; then
  export CARGO_NET_OFFLINE=true
  export GOPROXY=off
  if ! git -C "$node_repo" cat-file -e "${pin}^{commit}" 2>/dev/null; then
    echo "verify-release: local node repository does not contain pinned commit $pin: $node_repo" >&2
    exit 1
  fi
  if [[ ! -f "$library_dir/Cargo.toml" || ! -f "$library_dir/Cargo.lock" ||
        ! -d "$library_dir/src" || ! -d "$library_dir/keys" ]]; then
    echo "verify-release: pinned proofs directory must contain Cargo.toml, Cargo.lock, src/, and keys/: $library_dir" >&2
    exit 1
  fi
  # Use the same local library inputs in both the opening and key checks.
  mkdir "$work/proofs"
  cp -R "$library_dir"/{Cargo.toml,Cargo.lock,src,keys} "$work/proofs/"
  library_dir="$work/proofs"
else
  echo "== Staging pinned ghost-node ($pin) and proof library ($library_rev) =="
  node_repo="$work/node.git"
  git init --quiet --bare "$node_repo"
  git -C "$node_repo" fetch --quiet --depth=1 --no-tags \
    https://github.com/ghostcoin-core/ghost-node.git "$pin"
  test "$(git -C "$node_repo" rev-parse FETCH_HEAD)" = "$pin"

  library_repo="$work/library.git"
  git init --quiet --bare "$library_repo"
  git -C "$library_repo" fetch --quiet --depth=1 --no-tags \
    https://github.com/ghostcoin-core/ghost.git "$library_rev"
  test "$(git -C "$library_repo" rev-parse FETCH_HEAD)" = "$library_rev"
  mkdir "$work/library"
  git -C "$library_repo" archive "$library_rev" -- proofs/Cargo.toml proofs/Cargo.lock proofs/keys proofs/src \
    | tar -xf - -C "$work/library"
  library_dir="$work/library/proofs"
fi

# Always archive the exact pinned commit so offline runs ignore dirty trees or other branches.
git -C "$node_repo" archive "$pin" | tar -xf - -C "$node_dir"

# The ledger checks require the release toolchain, including its patch level.
# Read the archived directive before spending time on the earlier proof suites.
# The ledger still checks the pinned release selector and runs it independently.
release_go=$(awk '$1 == "toolchain" {sub(/\r$/, ""); print $2}' "$node_dir/go.mod")
if [[ ! "$release_go" =~ ^go[0-9]+\.[0-9]+\.[0-9]+$ ]]; then
  echo "verify-release: expected one exact toolchain in the pinned go.mod" >&2
  exit 1
fi
local_go=$(go env GOVERSION)
if [[ "$local_go" != "$release_go" ]]; then
  echo "verify-release: expected $release_go, found $local_go. Put $release_go first on PATH." >&2
  exit 1
fi

run_step() {
  local label=$1
  shift
  echo ""
  echo "== $label =="
  "$@"
}

run_step "Step 1/9: Ordinary v2 amount conservation (scripts/check-reveal-conservation.sh)" \
  scripts/check-reveal-conservation.sh

run_step "Step 2/9: Spend-once, openings, rootbatch, and retry (scripts/check-spend-once.sh --openings)" \
  scripts/check-spend-once.sh --openings "$node_dir" "$library_dir"

run_step "Step 3/9: Escrow ledger, issuance, supply, recovery, and headers (scripts/check-ledger.sh)" \
  scripts/check-ledger.sh "$node_repo"

run_step "Step 4/9: Protocol, consensus, network, PIR, client-crypto, and FFI (scripts/check-protocol.sh)" \
  scripts/check-protocol.sh "$node_repo"

run_step "Step 5/9: Cryptographic reductions and STARK math/security gates (scripts/check-security.sh)" \
  scripts/check-security.sh

run_step "Step 6/9: Full-circuit symbolic AIR proofs (scripts/check-circuits.sh)" \
  scripts/check-circuits.sh

run_step "Step 7/9: AST-extracted Rust/Go code proofs and Plonky3 evaluator bridge (scripts/check-codeproofs.sh)" \
  scripts/check-codeproofs.sh "$node_repo"

run_step "Step 8/9: Verification coverage matrix and zero-sorry audit (proofs/verification/check-coverage.py)" \
  python3 -B proofs/verification/check-coverage.py

echo ""
echo "== Step 9/9: Production root-key digests and post-merge derivation gate =="

cat > "$work/extract_go_consts.go" <<'GO'
package main

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strconv"
)

func evalString(expr ast.Expr) (string, error) {
	switch e := expr.(type) {
	case *ast.BasicLit:
		if e.Kind != token.STRING {
			return "", fmt.Errorf("expected string literal, got %s", e.Kind)
		}
		return strconv.Unquote(e.Value)
	case *ast.BinaryExpr:
		if e.Op != token.ADD {
			return "", fmt.Errorf("unsupported binary operator %s", e.Op)
		}
		left, err := evalString(e.X)
		if err != nil {
			return "", err
		}
		right, err := evalString(e.Y)
		if err != nil {
			return "", err
		}
		return left + right, nil
	default:
		return "", fmt.Errorf("unsupported constant expression %T", expr)
	}
}

func main() {
	if len(os.Args) != 2 {
		fmt.Fprintln(os.Stderr, "usage: extract_go_consts <node-dir>")
		os.Exit(2)
	}
	fset := token.NewFileSet()
	target := filepath.Join(os.Args[1], "core", "ghostpriv", "verifier_cgo_productionroot.go")
	file, err := parser.ParseFile(fset, target, nil, 0)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	wanted := map[string]bool{
		"productionBundleRootKeyHex":    true,
		"productionBundleRootKeySHA256": true,
		"productionPublicRootKeyHex":    true,
		"productionPublicRootKeySHA256": true,
	}
	out := make(map[string]string)
	for _, decl := range file.Decls {
		gen, ok := decl.(*ast.GenDecl)
		if !ok || gen.Tok != token.CONST {
			continue
		}
		for _, spec := range gen.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			for i, ident := range vs.Names {
				if !wanted[ident.Name] {
					continue
				}
				if _, exists := out[ident.Name]; exists {
					fmt.Fprintf(os.Stderr, "duplicate const %s\n", ident.Name)
					os.Exit(1)
				}
				if i >= len(vs.Values) {
					fmt.Fprintf(os.Stderr, "const %s missing explicit value\n", ident.Name)
					os.Exit(1)
				}
				val, err := evalString(vs.Values[i])
				if err != nil {
					fmt.Fprintf(os.Stderr, "const %s: %v\n", ident.Name, err)
					os.Exit(1)
				}
				out[ident.Name] = val
			}
		}
	}
	if len(out) != len(wanted) {
		fmt.Fprintf(os.Stderr, "expected %d root-key constants, found %d\n", len(wanted), len(out))
		os.Exit(1)
	}
	enc := json.NewEncoder(os.Stdout)
	if err := enc.Encode(out); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
GO

GO111MODULE=off GOPROXY=off go run "$work/extract_go_consts.go" \
  "$node_dir" > "$work/node_root_keys.json"

python3 -B - "$repo_root/proofs" "$library_dir" "$work/node_root_keys.json" <<'PY'
import hashlib
import json
import re
import sys
from pathlib import Path

proofs_dir = Path(sys.argv[1])
pinned_proofs_dir = Path(sys.argv[2])
node_consts = json.loads(Path(sys.argv[3]).read_text(encoding="utf-8"))

ROOT_KEY_BYTES = 124
LOWER_HEX = re.compile(r"^[0-9a-f]+$")


def read_strict_hex(path: Path, expected_chars: int) -> str:
    raw = path.read_text(encoding="utf-8")
    text = raw[:-1] if raw.endswith("\n") else raw
    if len(text) != expected_chars or not LOWER_HEX.fullmatch(text):
        raise SystemExit(
            f"verify-release: {path} must be exactly {expected_chars} lower-case hex characters"
        )
    return text


ffi_lines = {
    line.strip()
    for line in (proofs_dir / "src" / "ffi.rs").read_text(encoding="utf-8").splitlines()
}

specs = [
    (
        "bundle-root-key",
        'pub const PRODUCTION_BUNDLE_ROOT_KEY_SHA256: &str = include_str!("../keys/bundle-root-key.sha256");',
        "productionBundleRootKeyHex",
        "productionBundleRootKeySHA256",
    ),
    (
        "public-root-key",
        'pub const PRODUCTION_PUBLIC_ROOT_KEY_SHA256: &str = include_str!("../keys/public-root-key.sha256");',
        "productionPublicRootKeyHex",
        "productionPublicRootKeySHA256",
    ),
]

digests = {}
for stem, ffi_const_line, go_hex_const, go_sha_const in specs:
    hex_path = proofs_dir / "keys" / f"{stem}.hex"
    sha_path = proofs_dir / "keys" / f"{stem}.sha256"
    key_hex = read_strict_hex(hex_path, 2 * ROOT_KEY_BYTES)
    key_sha = read_strict_hex(sha_path, 64)
    computed = hashlib.sha256(bytes.fromhex(key_hex)).hexdigest()
    if computed != key_sha:
        raise SystemExit(
            f"verify-release: SHA-256 mismatch for {hex_path}: computed {computed}, pinned {key_sha}"
        )
    if ffi_const_line not in ffi_lines:
        raise SystemExit(
            f"verify-release: proofs/src/ffi.rs missing exact pin line: {ffi_const_line}"
        )
    pinned_hex = read_strict_hex(
        pinned_proofs_dir / "keys" / f"{stem}.hex", 2 * ROOT_KEY_BYTES
    )
    pinned_sha = read_strict_hex(pinned_proofs_dir / "keys" / f"{stem}.sha256", 64)
    if pinned_hex != key_hex or pinned_sha != key_sha:
        raise SystemExit(
            f"verify-release: pinned proof library {stem} disagrees with proofs/keys/"
        )
    if node_consts.get(go_hex_const) != key_hex or node_consts.get(go_sha_const) != key_sha:
        raise SystemExit(
            f"verify-release: pinned ghost-node {go_hex_const}/{go_sha_const} disagrees with proofs/keys/{stem}"
        )
    digests[stem] = key_sha
    print(
        f"verified {stem}: sha256={key_sha} ({ROOT_KEY_BYTES} bytes, matches ffi.rs, pinned library, and ghost-node)"
    )

if digests["bundle-root-key"] == digests["public-root-key"]:
    raise SystemExit("verify-release: bundle and public root keys must have distinct digests")
PY

scripts/check-production-root-keys-job.sh

bundle_sha=$(tr -d '\n' < proofs/keys/bundle-root-key.sha256)
public_sha=$(tr -d '\n' < proofs/keys/public-root-key.sha256)

echo ""
echo "== Ghost Release Formal Verification Summary =="
echo "ghost revision:            $ghost_rev"
echo "pinned ghost-node commit:  $pin"
echo "pinned proof-library rev:  $library_rev"
echo "bundle-root-key sha256:    $bundle_sha"
echo "public-root-key sha256:    $public_sha"
echo "status:                    ALL 9 VERIFICATION STAGES PASSED"
