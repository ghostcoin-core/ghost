#!/usr/bin/env bash
# Verifiable build of the Specter web app into webapp/dist.
#
#   1. checks that the pinned toolchain (the one CI uses) is installed, and
#      installs the pinned nightly toolchain of the threaded module if it is
#      missing;
#   2. fetches the crates Cargo.lock pins and those the nightly standard
#      library's own lock file pins, and nothing else;
#   3. builds the two WebAssembly modules offline, with --locked, with every
#      local path remapped so neither depends on where it was built:
#      - the single-thread module, with SIMD (+simd128), on the pinned
#        toolchain;
#      - the threaded module (feature `threads`: the proofs crate's
#        `parallel` feature over a pool of Web Workers), with SIMD, threads
#        and atomics (+atomics,+bulk-memory,+mutable-globals) on a shared,
#        imported memory, on the pinned nightly toolchain with the standard
#        library rebuilt for atomics (-Z build-std); the page loads it when
#        it is cross-origin isolated and falls back to the single-thread
#        module otherwise;
#   4. copies the page, its modules and both WebAssembly modules into dist
#      (with GHOST_PIN_FILE set, that pin too, as pin.json) and writes
#      dist/SHA256SUMS.
#
# Anyone can run it on the same commit and compare SHA256SUMS with a
# published one; webapp/README.md explains how.
#
# Usage: webapp/build.sh [--modules]
#
# With --modules it prints the page's modules (see page_modules below), one
# per line, and builds nothing.
set -euo pipefail

toolchain="1.99.1"
# A 1.99 nightly (1.99.0-nightly, 2026-08-12), the compiler line of the
# pinned stable toolchain: the 1.101 nightlies panic while type-checking
# p3-monty-31 (into_parallel_byte_streams), which 1.99 compiles.
threads_toolchain="nightly-2026-08-13"
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd "$here/.." && pwd)"
manifest="$here/wasm/Cargo.toml"
module="$here/wasm/target/wasm32-unknown-unknown/release/ghost_webapp_wasm.wasm"
# The threaded module builds into a target directory of its own.
threads_target="$here/wasm/target/threads"
threads_module="$threads_target/wasm32-unknown-unknown/release/ghost_webapp_wasm.wasm"
dist="$here/dist"
cargo_home="${CARGO_HOME:-$HOME/.cargo}"
rustup_home="${RUSTUP_HOME:-$HOME/.rustup}"
# The threaded module's shared memory: 64 MiB to start, 4 GiB at most. The
# page creates it with exactly these limits (src/threads.mjs).
threads_initial_memory=67108864
threads_max_memory=4294967296
# The page's own files, in the order they are copied.
files=(index.html style.css favicon.svg)

# The page's modules, the names in src without .mjs, into `modules`: those
# index.html loads and, in turn, every module one of them names by a relative
# path, in an import or an export ... from "./x.mjs", an import("./x.mjs"),
# or a new URL("./x.mjs", import.meta.url), which is how the page starts its
# worker and the worker its prover threads. Followed rather than listed, so
# a module the page or a worker loads cannot be left out of dist.
modules=()
page_modules() {
  local q="[\"']" name='[A-Za-z0-9_-]+'
  local queue=() seen=" " i=0 m found
  while read -r m; do
    queue+=("$m")
  done < <(grep -oE "<script[^>]* src=${q}src/${name}\.mjs${q}" "$here/index.html" \
    | sed -E "s|.*src/(${name})\.mjs.*|\1|")
  if [ "${#queue[@]}" -eq 0 ]; then
    echo "index.html loads no module from src" >&2
    return 1
  fi
  while [ "$i" -lt "${#queue[@]}" ]; do
    m="${queue[$i]}"
    i=$((i + 1))
    if [[ "$seen" == *" $m "* ]]; then
      continue
    fi
    if [ ! -f "$here/src/$m.mjs" ]; then
      echo "the page loads src/$m.mjs, which does not exist" >&2
      return 1
    fi
    seen="$seen$m "
    modules+=("$m")
    while read -r found; do
      queue+=("$found")
    done < <(grep -oE "(from|import)[[:space:]]*\(?[[:space:]]*${q}\./${name}\.mjs${q}|new URL\([[:space:]]*${q}\./${name}\.mjs${q}" \
      "$here/src/$m.mjs" | sed -E "s|.*\./(${name})\.mjs.*|\1|")
  done
}
page_modules
if [ "${1:-}" = "--modules" ]; then
  printf '%s\n' "${modules[@]}"
  exit 0
fi

if ! rustup run "$toolchain" rustc --version >/dev/null 2>&1; then
  echo "Rust $toolchain is not installed. Install it with:" >&2
  echo "  rustup toolchain install $toolchain --profile minimal --target wasm32-unknown-unknown" >&2
  exit 1
fi
rustup run "$toolchain" rustc --version
if ! rustup run "$threads_toolchain" rustc --version >/dev/null 2>&1 \
  || ! rustup component list --installed --toolchain "$threads_toolchain" | grep '^rust-src' >/dev/null; then
  echo "installing $threads_toolchain for the threaded module" >&2
  rustup toolchain install "$threads_toolchain" --profile minimal --component rust-src --target wasm32-unknown-unknown
fi
rustup run "$threads_toolchain" rustc --version

# The only network access: the crates and the Plonky3 revision Cargo.lock pins.
cargo "+$toolchain" fetch --locked --manifest-path "$manifest"
# And the crates the nightly standard library depends on, which the offline
# -Z build-std build below needs in the cache: rust-src brings their sources'
# lock file, not the crates.
cargo "+$threads_toolchain" fetch --locked -Z build-std=std,panic_abort --target wasm32-unknown-unknown \
  --manifest-path "$manifest"

# Cargo incorporates the absolute paths of local crates outside its
# workspace in their identifiers before rustc remaps diagnostic paths.
# Put the same sources under one temporary workspace, with the web app's
# manifest, lockfile and release profiles. Keep the nested workspaces
# separate and use relative paths for the two dependencies.
export CARGO_TARGET_DIR="$here/wasm/target"
mkdir -p "$CARGO_TARGET_DIR"
workspace="$(mktemp -d "$CARGO_TARGET_DIR/workspace.XXXXXXXX")"
clean_workspace() {
  local entry
  for entry in src client proofs Cargo.toml Cargo.lock; do
    if [[ -L "$workspace/$entry" || -f "$workspace/$entry" ]]; then
      unlink "$workspace/$entry"
    fi
  done
  rmdir "$workspace"
}
trap clean_workspace EXIT
ln -s "$here/wasm/src" "$workspace/src"
ln -s "$repo/client" "$workspace/client"
ln -s "$repo/proofs" "$workspace/proofs"
sed -e 's|path = "../../client"|path = "client"|' \
    -e 's|path = "../../proofs"|path = "proofs"|' \
    -e '/^\[workspace\]$/a\
exclude = ["client", "proofs"]' "$manifest" > "$workspace/Cargo.toml"
cp "$here/wasm/Cargo.lock" "$workspace/"
manifest="$workspace/Cargo.toml"

# Keep paths containing spaces together. The last remap also removes the
# host triple from source paths in the rebuilt standard library.
threads_sysroot="$(rustc "+$threads_toolchain" --print sysroot)"
build_flags() {
  local IFS=$'\x1f'
  local flags=(
    "--remap-path-prefix=$repo=/ghost"
    "--remap-path-prefix=$cargo_home=/cargo"
    "--remap-path-prefix=$rustup_home=/rustup"
    "--remap-path-prefix=$threads_sysroot=/rustup/nightly"
    "$@"
  )
  printf '%s' "${flags[*]}"
}

CARGO_ENCODED_RUSTFLAGS="$(build_flags -Ctarget-feature=+simd128)" \
  cargo "+$toolchain" build --release --locked --offline --target wasm32-unknown-unknown --manifest-path "$manifest"

# Threads and atomics: a shared memory imported from the page, and the
# exports each prover thread's worker needs to give its instance its own
# stack and thread-local storage (src/thread.mjs).
threads_flags=(
  "-Ctarget-feature=+simd128,+atomics,+bulk-memory,+mutable-globals"
  "-Clink-arg=--shared-memory"
  "-Clink-arg=--import-memory"
  "-Clink-arg=--initial-memory=$threads_initial_memory"
  "-Clink-arg=--max-memory=$threads_max_memory"
  "-Clink-arg=--export=__stack_pointer"
  "-Clink-arg=--export=__wasm_init_tls"
  "-Clink-arg=--export=__tls_size"
  "-Clink-arg=--export=__tls_align"
)
CARGO_ENCODED_RUSTFLAGS="$(build_flags "${threads_flags[@]}")" \
  cargo "+$threads_toolchain" build --release --locked --offline --target wasm32-unknown-unknown \
  -Z build-std=std,panic_abort --features threads --target-dir "$threads_target" --manifest-path "$manifest"

rm -rf "$dist"
mkdir -p "$dist/src"
for f in "${files[@]}"; do
  cp "$here/$f" "$dist/$f"
done
for m in "${modules[@]}"; do
  cp "$here/src/$m.mjs" "$dist/src/$m.mjs"
done
cp "$module" "$dist/ghost_webapp_wasm.wasm"
cp "$threads_module" "$dist/ghost_webapp_wasm_threads.wasm"
# The self-hosted Red Hat Display and Red Hat Mono fonts and their licences.
cp -R "$here/fonts" "$dist/fonts"
# The deploy's pin (scripts/make-pin.mjs), when GHOST_PIN_FILE names one:
# served as pin.json beside the page, which starts its header chain there
# when it is newer than the pin in src/header.mjs. It is the one file of
# dist taken from the network rather than the commit; anyone can check it
# against a node with `node webapp/scripts/make-pin.mjs --check pin.json`.
if [ -n "${GHOST_PIN_FILE:-}" ]; then
  cp "$GHOST_PIN_FILE" "$dist/pin.json"
fi

(
  cd "$dist"
  find . -type f ! -path ./SHA256SUMS | sed 's|^\./||' | LC_ALL=C sort | while read -r f; do
    sha256sum "$f"
  done > SHA256SUMS
)
echo
echo "built $dist"
cat "$dist/SHA256SUMS"
