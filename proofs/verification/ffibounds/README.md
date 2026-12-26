# FFI input bounds, fail-closed status handling, and release gates

This package checks the boundary between the Go node (`ghost-node`, pinned at
commit `e839964e45246c31126f6a3777d0ea4face127d7`) and the Rust proof verifier
library (`proofs/src/ffi.rs`, `proofs/src/bounded.rs`, `proofs/src/stark.rs`,
and `ghostverifier/src/lib.rs`).

## What is proved

* **Untrusted input sizes and bounded decoding**
  ([DecodeBounds.lean](DecodeBounds.lean)):
  * Exact fixed and maximum byte lengths at all nine C FFI verification entry
    points: ordinary coin reveal v1 (`368`-byte statement, `1,638,747`-byte
    envelope), ordinary coin reveal v2 (`576`-byte statement, `1,638,987`-byte
    envelope), data reveal/revoke (`193`-byte statement, `1,638,747`-byte
    envelope), off-chain proof of holding (`162`-byte context), policy reveal
    (`720`-byte statement, `1,639,131`-byte envelope), policy action
    (`228`-byte statement, `1,412,221`-byte envelope, `1,411,072`-byte proof
    ceiling), statement checker preimage (`116`-byte statement, `1,411,169`-byte
    input, `1,411,072`-byte proof ceiling), bundle root (`124`-byte key,
    `11 + 655 * n` inputs, exact `1,638,400`-byte proof field), and public root
    (`124`-byte key, `11 + 84 * n` inputs, exact `1,638,400`-byte proof field).
    Standalone proofs are bounded by `PROOF_MAX_BYTES` (`2,097,152` bytes) and
    `PROOF_FIELD_BYTES` (`1,638,400` bytes).
  * Every null pointer, wrong parameter/statement length, empty proof, or
    oversized proof is refused before reading or decoding.
  * Structural resource-conservation proofs over arbitrary deserialization
    traces in `proofs/src/bounded.rs`: `STARK_PROOF_BUDGET` (`32,768` sequences,
    `16,384` max sequence length, `1,500,000` elements, depth `24`) and
    `LAYER_PROOF_BUDGET` (`65,536` sequences, `16,384` max sequence length,
    `2,000,000` elements, depth `24`) bound container counts, per-sequence
    lengths, total elements, and nesting depth before allocation. Non-canonical
    encodings and non-zero trailing bytes are rejected, and any canonical proof
    has a unique fixed-width zero-padded framing.
* **Fail-closed status and panic-to-unverifiable routing**
  ([StatusSafety.lean](StatusSafety.lean)):
  * Only `GHOST_PROOFS_ACCEPTED` (`0`) yields acceptance across the Rust FFI,
    the Go cgo bridge, `VerifyPreimage`, the EVM statement checker (`0x61`),
    and the transaction pool `ProofGate`.
  * Every non-zero status code (`1` rejected, `2` malformed input, `3` bad
    argument, `4` panicked, or any unknown integer) is refused.
  * A caught Rust panic (`GHOST_PROOFS_PANICKED = 4`, mapped to
    `"verifier panicked"` in `verifier_cgo.go`, or direct `ErrVerifierPanic`)
    routes to `ErrVerifierPanic` in `preimage.go`, sets sticky
    `ErrStatementUnverifiable` with zero returned gas in the EVM statement
    checker (never returning `1` and never silently returning `0`), and maps to
    `ErrProofUnsupported` in `ProofGate` (never penalizing peers or senders).
* **Build-tag matrix and production root-key gate**
  ([ReleaseGate.lean](ReleaseGate.lean)):
  * `ghostrelease` and `ghosttreetest14` are mutually exclusive at compile time
    (`depth_refuse.go`); every compiling release build uses tree depth `32`.
  * `ghostrelease` without `cgo` on Linux or macOS fails to compile
    (`verifier_release_guard.go`).
  * Unlinked (`nocgo`) builds always fail closed on every individual proof,
    holding check, bundle root, public root, and public network startup.
  * `ghostproofs`-only builds without `ghostrelease` do not enable default
    root verification and fail closed on public network startup.
  * Production root-key loading requires valid hex, exact `124`-byte length,
    matching little-endian path word (`1` bundle or `2` public), SHA-256 match
    against the embedded Go digest, and `ghost_root_key_is_production` returning
    `0` against the pinned digests in `proofs/keys/*.sha256`; failing any check
    fails closed and blocks public network startup.
* **Source pinning and live observations** ([FfiLayout.lean](FfiLayout.lean),
  [FfiRows.lean](FfiRows.lean), [FfiCases.lean](FfiCases.lean)):
  * [project.py](project.py) pins exact SHA-256 digests of 9 files in `ghost`
    and 30 files in `ghost-node`, runs [project.go](project.go) to cross-check
    all C headers, Rust constants, Go AST constants, build tags, `catch_unwind`
    guards on all 11 `extern "C"` functions, and root-key SHA-256 files, and
    compares `FfiLayout.lean` byte-for-byte.
  * The Go overlay [record_test.go](record_test.go) executes live `ghostpriv`
    nocgo, `VerifyPreimage`, and envelope-length tests against `ghost-node` and
    exports `FfiRows.lean`, checked by Lean in [FfiCases.lean](FfiCases.lean),
    alongside upstream panic and release-guard tests in `core/vm`,
    `core/txpool`, `core/ghosttree`, and `eth`.

## Assumptions and limits

This proof checks the FFI size guards, bounded deserialization state machine,
status and panic error routing, build-tag matrix, and production root-key
acceptance conditions as modeled from the pinned Rust and Go sources. It
assumes:

* C ABI calling-convention soundness and caller-supplied pointer readability
  for the passed byte lengths when pointers are non-null.
* Correctness of the Rust compiler, Go compiler, cgo runtime, `postcard`
  deserializer plumbing, and `std::panic::catch_unwind` unwinding configuration
  (`panic = "unwind"`).
* Cryptographic soundness of Plonky3 FRI/STARK verification, SHA-256, and
  Keccak-256.
* Fidelity of the Lean definitions to the pinned source files beyond the
  constants, build tags, guards, and runtime cases extracted by `project.py`
  and `project.go`.

## Reproduce

With Lean 4.24.0, Go 1.26+, and Python 3 on `PATH`, run from the repository
root (passing the pinned `ghost-node` checkout and a fresh work directory):

```bash
python3 -B proofs/verification/ffibounds/project.py <ghost-node-dir> <work-dir>
python3 -B proofs/verification/ffibounds/check.py <work-dir>
```
