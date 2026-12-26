# Code-Level Rust, Evaluator, and Go Proofs

This directory checks code-level invariants directly against mechanically
extracted Rust and Go ASTs, bridges Plonky3's degree-8 BabyBear out-of-domain
evaluator to symbolic AIR constraints, and cross-checks every extracted
definition against live compiled Rust, Plonky3, and Go execution.

## Architecture and Scope

All source-to-Lean translations are generated mechanically from pinned
production source files and compared byte-for-byte by `project.py`:

| File | Role |
| --- | --- |
| `extract_rust.rs` | Parses pinned Rust files with `syn 2.0.119` (locked in `proofs/Cargo.lock`) and emits `ExtractedRust.lean`. |
| `ExtractedRust.lean` | Mechanically translated Rust functions from `proofs/src/{amount,binding,bounded,hash,reveal_v2,stark}.rs` and `client/src/header_chain.rs`. |
| `RustBuilderProofs.lean` | 29 theorems on the AST-translated Rust amount guard, 623+32=655 statement builder, BabyBear `from_u8` Montgomery round-trip, bounded decoder budgets, and header time guard. |
| `EvaluatorBridge.lean` | 23 theorems formalizing `EF8 = BB[X]/(X^8 - 11)`, direct binomial convolution, all three periodic coset interpolation branches (on-domain, zero-point mean, off-domain adjusted barycentric), concrete ordered `VerifierConstraintFolder` accumulation vs. symbolic Horner evaluation, trace/domain equivalence, and ordered public-value forwarding. |
| `extract_go.go` | Parses pinned `ghost-node` Go files with stdlib `go/parser` and `go/ast` and emits `ExtractedGo.lean`. |
| `ExtractedGo.lean` | Mechanically translated pure Go functions from `consensus/ghostrules/{params,reward,timestamp}.go`, `core/types/tx_ghost_private.go`, and `core/ghostpriv/{ghostpriv,reveal,escrow}.go`. |
| `GoCoreProofs.lean` | 33 theorems on the AST-translated Go block reward (monotonicity, tail floor, upper bound), timestamp admissibility, fee split conservation/refusal, v1/v2 reveal dispatch, escrow conservation/non-underflow/trace invariance, and cross-language Rust/Go equivalences. |
| `diff_rust.rs` | Staged unit test running compiled `ghost-proofs` and Plonky3 (`BabyBear`, `BinomialExtensionField`, `interpolate_coset`, `VerifierConstraintFolder`). |
| `record_test.go` | Go `-overlay` test running compiled `ghost-node` (`BlockReward`, `CheckTimestamp`, `WindowStart`, `WindowFeeGas`, `CoverGas`, `DecodeReveal`, `readAmount`, `EscrowSlot`). |
| `ObservedCases.lean` | Mechanically recorded outputs from live Rust, Plonky3, and Go runs. |
| `DifferentialProofs.lean` | 18 kernel-checked (`by decide`) differential theorems matching live compiled Rust, Plonky3, and Go outputs against `ExtractedRust`, `EvaluatorBridge`, and `ExtractedGo`. |
| `project.py` | Verifies SHA-256 pins of all 14 Rust and Go sources, regenerates `ExtractedRust.lean`, `ExtractedGo.lean`, and `ObservedCases.lean`, and enforces byte-for-byte equality. |
| `check.py` | Scans for forbidden proof tokens, compiles all 7 modules with Lean 4.24.0 (`-DwarningAsError=true`), verifies exact theorem names and standard axioms only, and runs 17 negative and source-mutation controls. |

## Pinned Inputs

`project.py` verifies SHA-256 digests of 7 Rust files in this repository
(`proofs/src/{amount,binding,bounded,hash,reveal_v2,stark}.rs` and
`client/src/header_chain.rs`) and 7 Go files from `ghost-node` commit
`1771252e8b530cbb9b5547d5ecdb3ed998767731`
(`consensus/ghostrules/{params,reward,timestamp}.go`,
`core/types/tx_ghost_private.go`, and
`core/ghostpriv/{ghostpriv,reveal,escrow}.go`). Any edit to those files fails
`project.py` until reviewed and re-projected.

## Trusted Computing Base and Assumptions

This package proves properties of the extracted pure functions and algebraic
evaluator model. The following remain outside the Lean proof boundary and form
the trusted computing base (TCB):

- **Translation and harness code:** `extract_rust.rs`, `extract_go.go`,
  `diff_rust.rs`, `record_test.go`, `project.py`, and `check.py`.
- **Proof checker:** Lean 4.24.0 kernel and its standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`). No `sorry`, `admit`, custom
  `axiom`, or `native_decide` is permitted.
- **Unextracted runtime boundaries:** Go `StateDB` storage reads/writes,
  snapshot rollback, log emission, registered-policy destination checks, EVM
  execution, cgo FFI marshaling, P2P/RPC networking, and database persistence.
  For `escrow.go`, `extract_go.go` extracts the pure accounting transitions and
  guards (`Balanced`, `take`, `closeIfEmpty`, `close`, and slot state
  transitions); state-DB side effects remain outside the extracted model.
- **Cryptographic and compiler assumptions:** Keccak-256 collision and
  preimage resistance, Poseidon2 and FRI/DEEP cryptographic soundness inside
  Plonky3, and faithful compilation by `rustc` and the Go compiler.

## `cargo-hax` Feasibility Probe

Before adopting the self-contained `syn`-based Rust extractor, standalone
`cargo-hax 0.5.1` (commit `c11a456ec29ac39154cd5e98bc5a9dab26496b39`) was
tested empirically against `proofs/`:

1. **Standalone CLI limitations:** `cargo hax json` and
   `cargo hax into legacy-lean` abort immediately because the standalone binary
   ships without the separate hax frontend and engine; only `cargo hax into lean`
   (`charon` + `aeneas`) is available.
2. **On-demand network and nightly downloads:** `cargo hax into lean` fetches
   external `charon` and `aeneas` binaries plus a nightly Rust toolchain
   (`rustc nightly-2026-11-25` with `rustc-dev`, `llvm-tools`, `rust-src`, and
   `miri`) on demand, which is incompatible with deterministic offline CI on
   stable Rust 1.99.1.
3. **Crate-closure and lifetime-constraint failures:** On `ghost-proofs`,
   `charon` runs with `--start-from crate` across the full Plonky3 dependency
   closure. Even on an isolated zero-dependency copy of `proofs/src/amount.rs`,
   `aeneas` exits with code 1 on `conservation_carries`
   (`Unimplemented: found an occurrence of a lifetime constraint relating a
   higher-ranked lifetime to a free lifetime` on `.into_iter().all(amount_is_valid)`).
4. **Incompatible Lean output:** On a minimal 4-line slice (`amount_is_valid`
   alone), `aeneas` emits Lean `module` syntax targeting `leanprover/lean4:v4.36.0`
   with external Lake git dependencies (`aeneas`, `hax-lean`), which Lean 4.24.0
   rejects (`'module' keyword is experimental and not enabled here`) and which
   violates this repository's zero-external-Lean-package rule.

For these reasons, CI does not invoke or download `cargo-hax`. Instead,
`extract_rust.rs` parses the pinned Rust ASTs with `syn 2.0.119` (already
locked in `proofs/Cargo.lock`), `extract_go.go` parses the pinned Go ASTs with
stdlib `go/parser` and `go/ast`, and live compiled differential runs cross-check
the generated Lean definitions against real Rust, Plonky3, and Go execution.

## Reproduction

Requires Lean 4.24.0, Rust 1.99.1, Go 1.26.9, Python 3, and a checkout of
`ghost-node` at commit `1771252e8b530cbb9b5547d5ecdb3ed998767731`.

From the repository root:

```sh
WORK=$(mktemp -d)
python3 -B proofs/verification/codeproofs/project.py <path-to-ghost-node> "$WORK"
python3 -B proofs/verification/codeproofs/check.py "$WORK"
rm -rf "$WORK"
```

Expected result:

- `project.py` verifies all 14 SHA-256 source pins, builds and runs the AST
  extractors and live differential tests, and confirms byte-for-byte equality
  of `ExtractedRust.lean`, `ExtractedGo.lean`, and `ObservedCases.lean`.
- `check.py` compiles all 7 Lean modules with `-DwarningAsError=true`,
  verifies all 103 theorems depend only on `{propext, Classical.choice,
  Quot.sound}`, and confirms the Lean kernel rejects all 17 negative and
  source-mutation controls.
