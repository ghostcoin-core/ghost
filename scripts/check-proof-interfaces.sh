#!/usr/bin/env bash
# The marker witness builder is test-only. Run the C interface separately
# against the standard library build. Do not accept an empty test binary.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
features=()

check_suite() {
  local name=$1 count=$2
  shift 2
  cargo test --manifest-path proofs/Cargo.toml --release --locked "${features[@]}" \
    --test "$name" -- --test-threads=1 "$@" | tee "$work/report"
  if ! grep -Fq "test result: ok. $count passed; 0 failed; 0 ignored;" "$work/report"; then
    echo "Expected $count passing tests in $name" >&2
    exit 1
  fi
}

case "${1:-}" in
  markers)
    features=(--features "parallel,unsettled-points-test")
    check_suite marker_absence 6
    check_suite marker_ordering 7
    check_suite content_fingerprint 3
    check_suite salted_data 15
    check_suite data_hold 3
    check_suite properties 9 hold_
    ;;
  roots)
    check_suite layers_ffi 2
    ;;
  *)
    echo "usage: $0 markers|roots" >&2
    exit 2
    ;;
esac
