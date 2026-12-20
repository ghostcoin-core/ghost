#!/usr/bin/env bash
# The release compiler wrapper. Cargo's crate identifiers depend on the
# checkout path of out-of-workspace libraries and the platform that runs
# each build script. Give only the WebAssembly crates stable identifiers.
# Include enabled cfgs so builds of the same package in the standard
# library and the application (e.g. hashbrown) stay distinct.
set -euo pipefail

compiler=$1
shift
args=("$@")
target=
metadata=
cfgs=()
for ((i=1; i<${#args[@]}; i++)); do
  case "${args[i-1]}" in
    --target) target="${args[i]}" ;;
    --cfg) cfgs+=("${args[i]}") ;;
    -C) if [[ ${args[i]} == metadata=* ]]; then metadata=$i; fi ;;
  esac
done
if [[ $target == wasm32-unknown-unknown && -n $metadata ]]; then
  id=$(printf '%s\0' "$CARGO_PKG_NAME" "$CARGO_PKG_VERSION" "${cfgs[@]}" | sha256sum)
  args[metadata]="metadata=${id%% *}"
fi
exec "$compiler" "${args[@]}"
