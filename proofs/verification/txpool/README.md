# Transaction pool routing, capacity, marker guard, and proof admission

This verification package checks the transaction pool admission boundaries
against the pinned `ghost-node` commit (`b4692366`). It combines AST constant
and guard extraction, live Go test observations through a temporary overlay,
and universally quantified Lean 4 proofs.

## What the kernel checks

- [PoolLayout](PoolLayout.lean) is generated from the pinned node's Go AST by
  [project.go](project.go). It records every transaction type byte, envelope
  size, reveal/action/bundle cap, account-pool default cap, price bump,
  signature-queue size, and proof-carrying `0x52` admission parameter, while
  checking exact switch arms and statement order in the Go sources.
- [PoolRouting](PoolRouting.lean) proves deterministic, disjoint subpool
  routing across all transaction type bytes: `0x52` routes to `LegacyPool`
  (when ghost accounts are active), `{0x50, 0x51, 0x53, 0x54, 0x55, 0x56}`
  route to `ghostpool`, and `BlobPool` refuses every type. Binding
  transactions (`0x57`) are unconditionally refused by all subpools,
  `FilterType`, and `ValidateTransaction`. Legacy Ethereum secp256k1 types
  (`0x00` through `0x04`) and direct reveals (`0x58`) are rejected before any
  state or proof work. Public roots (`0x56`) are excluded from announcement
  fetching (`FilterType`).
- [PoolCapacity](PoolCapacity.lean) proves bounded count, byte, slot, and gas
  invariants over arbitrary sequences of insertions, replacements, evictions,
  and block resets. In `ghostpool`, reveals stay within 16 entries and
  26,226,096 bytes, policy actions stay within 8 entries and 11,297,768 bytes,
  bundles stay within 2 entries and satisfy the exact gas equivalence
  `count <= bundleGasCapacity gasLimit` (at most 31 reveals at the 30,000,000
  block gas cap). In `LegacyPool`, replacements enforce strict fee-cap and
  tip-cap increase plus the exact `(100 + priceBump) / 100` threshold, remote
  evictions drop only strictly lower-priority non-local entries (never
  evicting pending entries for gapped arrivals), and proof-carrying `0x52`
  entries stay within `ProofTxMaxHeld = 4`.
- [MarkerGuard](MarkerGuard.lean) models `ghostpool`'s two-phase admission
  (`startReveal` / `finishReveal` and `startAction` / `finishAction`) where
  in-flight checks dedupe by transaction hash rather than reserving the marker
  or `(marker, nonce)` key before proof verification. Unverified or
  invalid-proof reveals and actions never occupy a slot and cannot block an
  honest concurrent submission for the same marker. Canonical spent markers
  are refused before proof verification and cleared cleanly on block reset.
  Duplicate markers obey first-verified-wins with coin (`0x50`) and policy
  (`0x53`) reveals sharing the coin marker domain and data reveals (`0x51`)
  isolated in the data domain. Account-pool replacements preserve exact entry
  count and key uniqueness without leaving phantom entries.
- [ProofAdmission](ProofAdmission.lean) proves three admission boundaries:
  1. Public roots (`0x56`) must carry at least 1 binding and at most
     `head.GasLimit / minBindingTxGas`, where `minBindingTxGas = 42,024`
     (`21,000 + 16 * (2 + 1,312)` for ML-DSA-44, strictly tighter than the
     legacy SLH-DSA divisor `21,544`, capping a 30,000,000-gas block at 713
     bindings). Zero counts fail at decode and over-limit counts fail before
     any state read or proof verification. Unmatched state bindings fail
     before verification, unsupported verifiers do not penalize peers, and no
     branch ever retains a public root in the pool.
  2. In `ProofGate.Check`, verifier panics (`ErrVerifierPanic`) and
     unsupported/domain faults (`ErrNoVerifier`, `ErrStatementUnsupported`,
     `ErrPreimageDomain`) map to `ErrProofUnsupported`. They are never
     charged by `ProofCharged`, never cached in `rejected`, and never bar the
     sender, while genuine proof failures charge peers and bar the sender for
     32 blocks. Per-head, peer-share (12 of 16), RPC-reserved (4 of 16), and
     per-sender (2 per head) bounds hold across all steps, and `ProofPeers`
     failure counts stay monotonic across head changes.
  3. Account transactions (`0x52`) above `ProofTxMaxBytes` (1,572,864 bytes)
     fail unread as charged `ErrProofTxOversized`; transactions between
     `AccountTxMaxBytes` (131,072 bytes) and `ProofTxMaxBytes` provisionally
     enter only with a non-nil recipient and at least `PreimageInputSize`
     (1,411,169) bytes of calldata; and statement-checker precompile gas for
     every input up to `ProofTxMaxBytes` stays below `MinBlockGasLimit`
     (28,000,000).
- [PoolRows](PoolRows.lean) and [PoolCases](PoolCases.lean) bind all models to
  live observations produced by [record_test.go](record_test.go) running
  against `./core/txpool/ghostpool` and `./core/txpool`.

## Reproduce

From the repository root, with a checkout of the pinned `ghost-node` revision
and Lean 4.24.0 on `PATH`:

```sh
python3 -B proofs/verification/txpool/project.py /path/to/ghost-node /tmp/txpool-work
python3 -B proofs/verification/txpool/check.py /tmp/txpool-work
```

[project.py](project.py) checks SHA-256 digests of all 35 pinned Go source and
test files, regenerates and byte-compares [PoolLayout.lean](PoolLayout.lean),
executes the overlay test [record_test.go](record_test.go) alongside nine
upstream pool tests across `./core/txpool`, `./core/txpool/ghostpool`, and
`./core/txpool/legacypool`, and byte-compares [PoolRows.lean](PoolRows.lean).

[check.py](check.py) compiles all seven Lean modules with
`-DwarningAsError=true`, enforces the exact theorem list and standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`, `admit`,
custom `axiom`, or `native_decide`, and confirms the kernel rejects twelve
deliberately false claims.

## Scope and assumptions

The proofs reason over deterministic abstractions of the pool state machines
and cross-check concrete transitions against the running Go code. They assume
correct Go runtime locking, hash collision resistance, signature and STARK
verifier soundness, and faithful encoding of RLP and fixed binary envelopes.
They do not prove Go goroutine deadlock freedom, network transport liveness,
peer discovery fairness, miner block-building profitability, or wall-clock
memory/latency bounds of the Go allocator.
