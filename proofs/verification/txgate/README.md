# Transaction type gate, account schemes and precompile gates

This package verifies the admission boundaries of the Ghost node's
transaction type gate, quantum-safe account signature schemes, ordinary
reveal v1/v2 layout separation, signature-verify precompile (`0x51`),
statement checker (`0x61`), and policy factory (`0x62`).

## What the model establishes

- [TypeGate](TypeGate.lean) proves that a Ghost chain admits a
  transaction type if and only if its byte lies in `0x50..0x57`
  (`0x50` coin reveal, `0x51` data reveal, `0x52` account transaction,
  `0x53` policy reveal, `0x54` policy action, `0x55` private bundle,
  `0x56` public root, `0x57` binding transaction). All secp256k1 types
  (`0x00..0x04`), the unactivated direct reveal (`0x58`), and every
  other byte outside `0x50..0x57` are refused. Only type `0x52` obtains
  a sender from a signer.
- [Schemes](Schemes.lean) proves the exact public-key and signature-size
  bijection across schemes `0x0001` (ML-DSA-44), `0x0002` (SLH-DSA),
  `0x0003` (ML-DSA-44 rescue), and `0x0004` (SLH-DSA rescue), proves
  that `0x0003` and `0x0004` normalize to the same canonical scheme
  `0x0003` and share identical address and key-identity preimages, and
  proves rescue-sunset monotonicity: once `ML_RESCUE_HEIGHT` is set to
  `H`, scheme `0x0003` is refused for all heights `h >= H` while
  `0x0004`, `0x0001`, and `0x0002` remain admitted, and when unset all
  four schemes pass. It also proves signing-hash domain separation
  between `0x52` (`ghost/account-tx/v1`) and `0x57`
  (`ghost/binding-tx/v1`), and proves envelope, gas, and binding-tag
  disjointness between `0x50` v1 (156-byte note) and v2 (380-byte note
  plus 16-byte lookup tag).
- [PrecompileSelector](PrecompileSelector.lean) proves that selecting one
  address gives the same result as building the full table, even for an
  arbitrary sequence of overwrites. It checks the activation order, both
  optional entries, uniqueness and membership of the warm address set
  and its inclusion in the reserved range. Configuration answers may
  change between calls.
- [Precompiles](Precompiles.lean) proves:
  - Signature verify (`0x51`) accepts only scheme `0x0001` and refuses
    every context starting with `ghost/tx/`, preventing collision with
    the transaction signing context `ghost/tx/v1`.
  - Statement checker (`0x61`) charges its gas schedule before checking
    arguments or invoking the verifier, requires a frozen caller, zero
    value, `CALL` or `STATICCALL`, and sole statement code `0x06`,
    leaves all coin balances unchanged, and treats `ErrNoVerifier`,
    `ErrStatementUnsupported`, and `ErrVerifierPanic` as sticky
    unverifiable failures (never returning word `0`).
  - Policy factory (`0x62`) requires a writable zero-value `CALL`,
    refuses reserved protocol and system addresses, freezes the
    constructor frame against all external call, creation, and
    self-destruct opcodes, and registers a policy only when construction
    and code deposit succeed.
- [TxGateCases](TxGateCases.lean) checks all model outputs against live
  observations recorded from the pinned node in [TxGateRows](TxGateRows.lean).

## Reproduce the checks

Run the projection and kernel checks against a local checkout of the
pinned `ghost-node` commit in the [verification environment](../README.md):

```sh
work=$(mktemp -d)
python3 -B proofs/verification/txgate/project.py /path/to/ghost-node "$work/txgate"
python3 -B proofs/verification/txgate/check.py "$work/txgate"
```

[project.py](project.py) checks SHA-256 digests for all 29 inspected Go
source files, runs [project.go](project.go) to parse the Go AST into
[TxGateLayout](TxGateLayout.lean) and compare it byte for byte, and runs
[record_test.go](record_test.go) as a `go test -mod=readonly` overlay to
exercise live decoding, scheme dispatch, rescue sunset, precompile
`0x51`, statement checker `0x61`, and policy factory `0x62`, comparing
[TxGateRows](TxGateRows.lean) byte for byte. The same command projects
[SelectorLayout](SelectorLayout.lean), checks nine changes to scratch
sources and records [eight activation combinations](SelectorRows.lean)
with [selector_test.go](selector_test.go). The comparison sorts warm
addresses because Go map iteration has no defined order.
[check.py](check.py)
compiles all Lean modules with `-DwarningAsError=true`, checks that only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) are
used, and verifies that 14 negative control claims are rejected.

## What remains assumed

The Lean modules model the control flow and arithmetic of the pinned Go
files rather than a full compiler semantics of Go or the EVM. The AST
extractor checks selected declarations, switch arms, opcode tables, and
the `callStatementChecker` panic branch as a drift detector. Selection
assumes the base table is read-only, a cloned map initially contains the
same entries and each feature check returns normally. The model keeps
contract implementations opaque. Full
cryptographic soundness of Keccak-256, ML-DSA-44, SLH-DSA, and the
underlying zero-knowledge proof verifier, as well as network transport,
mempool policies, and database persistence, remain outside this claim.
