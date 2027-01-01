#!/usr/bin/env bash
# Runs the shared CI steps, one step or all of them.
#
# Usage: scripts/ci-gate.sh [step]
#   step: benchmark-models, required-files, markdown-lint, shell-lint, rust-proofs, rust-client
#         or all. With no step, every step runs. rust-proofs runs the proofs
#         crate's fast default tests. Run scripts/check-proof-interfaces.sh
#         separately for the markers and roots jobs.
#         list-proofs-tests prints the integration tests rust-proofs
#         runs. CI runs the client in three parallel parts for header chains,
#         sampled verification and commitments. rust-client still runs it all locally.
#
# The commit-messages check is not here: it runs in CI from the base branch
# and needs the pull request's commit range.
set -euo pipefail

cd "$(dirname "$0")/.."

# The Rust toolchain CI pins. A machine-wide rustup home is used when the
# caller has not chosen one.
export RUSTUP_TOOLCHAIN="${RUSTUP_TOOLCHAIN:-1.99.1}"
if [ -z "${RUSTUP_HOME:-}" ] && [ -d /usr/local/rustup ]; then
  export RUSTUP_HOME=/usr/local/rustup
fi

need_tool() {
  if ! command -v "$1" >/dev/null 2>&1; then
    echo "ci-gate: $1 is not installed; the $2 step needs it" >&2
    exit 1
  fi
}

# Launch estimates, the historical stress reports and their consistency checks.
step_benchmark_models() (
  need_tool python3 benchmark-models
  cd benchmarks/tests
  python3 -B -m unittest \
    test_scale_budget test_scale_note_length test_scale_public_encoding \
    test_scale_recursion test_scale_restore test_scale_throughput \
    test_scale_labels test_scale_verdict test_scale_layer_witness \
    test_scale_phone_records test_serve test_summarize \
    test_scale_stage2.Restore test_scale_stage2.Aggregation test_scale_stage2.StageTwoVolumes
)

step_required_files() {
  local status=0
  scripts/check-required-files.sh || status=1
  scripts/test-release-source.sh || status=1
  need_tool python3 required-files
  python3 -B tests/genesis/test_derive_genesis.py -v || status=1
  python3 -B scripts/run_spec_checks.py || status=1
  python3 -B -m unittest discover -s scripts -p test_faucet_payout.py || status=1
  python3 -B scripts/consensus_check.py || status=1
  return "$status"
}

step_markdown_lint() {
  need_tool npx markdown-lint
  npx --yes markdownlint-cli2@0.14.0 "**/*.md" "#benchmarks/target" "#proofs/target" "#client/target"
}

step_shell_lint() {
  need_tool shellcheck shell-lint
  shellcheck scripts/*.sh .githooks/commit-msg
}

rust_crate() {
  local crate="$1"
  need_tool cargo "rust-$crate"
  cargo test --release --locked --manifest-path "$crate/Cargo.toml"
  cargo check --locked --manifest-path "$crate/Cargo.toml" --lib --target wasm32-unknown-unknown
}

# The sampled header and seal tests alone can take several minutes. Split
# by Cargo target so named and nested integration tests are covered too.
# Stop if the library ever gains other target types that need test commands.
rust_client_part() {
  local part="$1" names name group
  local tests=()
  local manifest=(--locked --manifest-path client/Cargo.toml)
  need_tool cargo rust-client
  need_tool jq rust-client
  names="$(cargo metadata "${manifest[@]}" --no-deps --format-version 1 | jq -er '
    if (.packages | length) != 1 then error("expected the client package alone") else . end
    | .packages[0].targets[]
    | if .kind == ["test"] then .name
      elif .kind == ["example"] and .name == "check_pin" then empty
      elif .kind == ["lib"] or .kind == ["custom-build"] then empty
      else error("unassigned client target: " + .name) end
  ')"
  while IFS= read -r name; do
    case "$name" in
      header_chain) group=headers ;;
      header_sample | seal_check) group=samples ;;
      *) group=commitments ;;
    esac
    if [ "$group" = "$part" ]; then
      tests+=(--test "$name")
    fi
  done <<< "$names"
  if [ "${#tests[@]}" -eq 0 ]; then
    echo "ci-gate: no client integration tests selected for $part" >&2
    exit 1
  fi
  echo "client integration tests: ${tests[*]}"
  if [ "$part" = headers ] || [ "$part" = samples ]; then
    if [ "$part" = samples ]; then tests+=(--example check_pin); fi
    cargo test --release "${manifest[@]}" --features parallel-headers "${tests[@]}"
  else
    cargo test --release "${manifest[@]}" --lib "${tests[@]}"
    cargo test --release "${manifest[@]}" --doc
    cargo check "${manifest[@]}" --lib --target wasm32-unknown-unknown
  fi
}

# Expensive proving jobs run separately. Four witness suites require
# a test-only feature and otherwise report zero tests.
proofs_separate_test() {
  case "$1" in
    layers | layers_* | mldsa_chunk) return 0 ;;
    marker_absence | marker_ordering | content_fingerprint | salted_data) return 0 ;;
    *) return 1 ;;
  esac
}

# Include new tests by default. The same list drives CI.
proofs_fast_tests() {
  local names name
  local fast=()
  need_tool cargo rust-proofs
  need_tool jq rust-proofs
  names="$(cargo metadata --locked --manifest-path proofs/Cargo.toml --no-deps --format-version 1 | jq -er '
    if (.packages | length) != 1 then error("expected the proofs package alone") else . end
    | .packages[0].targets[] | select(.kind == ["test"]) | .name
  ')" || return 1
  while IFS= read -r name; do
    if [ -n "$name" ] && ! proofs_separate_test "$name"; then
      fast+=("$name")
    fi
  done <<<"$names"
  if [ "${#fast[@]}" -eq 0 ]; then
    echo "ci-gate: no proofs integration tests selected" >&2
    return 1
  fi
  printf '%s\n' "${fast[@]}"
}

# The proofs crate's fast tests only: the library, doc and fast integration
# tests, then the wasm32 check, as the rust-proofs-core job of CI runs them. They
# build with the parallel feature, as that job does: proving is
# single-threaded without it.
rust_proofs_fast() {
  local names name
  local tests=()
  names="$(proofs_fast_tests)" || return 1
  while IFS= read -r name; do
    tests+=(--test "$name")
  done <<<"$names"
  echo "integration tests: ${tests[*]}"
  cargo test --release --locked --features parallel --manifest-path proofs/Cargo.toml --lib "${tests[@]}"
  cargo test --release --locked --features parallel --manifest-path proofs/Cargo.toml --doc
  cargo check --locked --manifest-path proofs/Cargo.toml --lib --target wasm32-unknown-unknown
}

run_step() {
  echo "== ci-gate: $1"
  case "$1" in
    benchmark-models) step_benchmark_models ;;
    required-files) step_required_files ;;
    markdown-lint) step_markdown_lint ;;
    shell-lint) step_shell_lint ;;
    rust-proofs) rust_proofs_fast ;;
    rust-client) rust_crate client ;;
    rust-client-headers | rust-client-samples | rust-client-commitments) rust_client_part "${1#rust-client-}" ;;
    # Prints the integration tests the rust-proofs step runs, for
    # scripts/check-ci-gate-fast.sh. Not part of "all".
    list-proofs-tests) proofs_fast_tests ;;
    *)
      echo "ci-gate: unknown step: $1" >&2
      echo "steps: benchmark-models required-files markdown-lint shell-lint rust-proofs rust-client rust-client-headers rust-client-samples rust-client-commitments all" >&2
      exit 2
      ;;
  esac
}

if [ "$#" -gt 1 ]; then
  echo "usage: scripts/ci-gate.sh [step]" >&2
  exit 2
fi

step="${1:-all}"
if [ "$step" = "all" ]; then
  for s in benchmark-models required-files markdown-lint shell-lint rust-proofs rust-client; do
    run_step "$s"
  done
  echo "ci-gate: all steps passed"
else
  run_step "$step"
fi
