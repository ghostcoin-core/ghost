# Shared storage across CALLCODE and DELEGATECALL

With the pinned node checkout, Lean 4.24.0 and a fresh build directory, run

```sh
python3 -B project.py "$NODE" "$BUILD/vmshared"
python3 -B check.py "$BUILD/vmshared"
```

Run this stage after [vmstateful](../vmstateful/README.md) to reuse trusted checked objects from the same build. The checker verifies the sibling sources and builds missing dependencies. The two runners use the inherited frame, gas, storage, intrinsic and rollback projections.

## What is proved

A public transaction enters an existing, mutable contract and invokes code from one distinct, nonempty ordinary account. The caller can write before and after the call. Either frame may fail. The replay computes the child state from the caller's live storage. Peer storage is absent from the interpreter inputs.

* [Context and gas](SharedContext.lean) derive the routing decision from the actual stack, balance and selected handlers. CALLCODE checks the operand against the caller's balance including the outer transfer. A nonzero operand adds a stipend. DELEGATECALL inherits the outer sender and value without a stipend. Neither moves balance to the code account. Both read the caller's committed and dirty slots and share its transient words and warm keys.
* [Replay](SharedReplay.lean) reuses the 132 defined and 110 invalid local rows checked by the stateful walk. An accepted replay reaches the selected invocation and terminates both frames. The cut lengths cannot select a second execution. [Dispatch](SharedBridge.lean) connects the computed result and gas to the caller's next step, including conditional branches, memory copying and return data. The child uses its own code boundaries. Retained logs use the caller's address and transaction-wide order.
* [Journal](SharedJournal.lean) and [revision tracking](SharedRevisions.lean) derive the two snapshots from the instruction edits. The next ID advances twice. A failed child drops its revision and restores its entry journal, keeping the target address warm. A failed parent restores its original journal and live revisions even after a successful child. [Readback](SharedReadback.lean) covers arbitrary slot keys, payer and caller balances, the unchanged code account, refund and log references.
* [Fees](SharedFees.lean) connects the per-step charges to public account admission, the refund cap, receipt, block gas pool, returned prepayment, beneficiary reward and burn. The [fixture seed](SharedSeed.lean) constructs the ledger used for [compiledJournal](SharedEvidence.lean). That theorem compares entry, child exit and parent exit against the same replay and database transitions.

## Evidence and limits

The [Go overlay](record_test.go) runs 40 synthetic transactions through the pinned core processor, 20 per mode. It records 1,468 parent and 766 child dispatches. Children succeed 28 times, revert six times and exit exceptionally six times. Six successful children are discarded by the parent. Cases include rewriting a cleared slot, shared transient data, capped grants, the store sentry, return data, jumps, log payloads and global indices.

The kernel compares each replay with the observed context, traces, gas, receipt, state samples and balances. A [test-only reader](revision.go) copies the live revision IDs and next ID without adding a snapshot. The test also commits and reopens the in-memory state and samples keys 0, 1 and 2 on both accounts. The runner checks 87 theorem names and their axiom reports, 29 altered method bodies, four changed projections and 87 deliberately false claims.

The proofs apply to an executable Lean projection. The [source checker](project.go) checks selected Go bodies, callback fields and ordering, and finite comparisons exercise the compiled implementation. They give no general Go compiler equivalence. Replay may reject a program outside its profile. The profile assumes consistent launch and account inputs, distinct sender, caller, code account and beneficiary, sufficient funding and integer and allocation bounds, ordinary non-native and non-frozen execution, no external cancellation and successful database operations. Code and transaction identities are opaque. The journal starts at the EVM snapshot after gas purchase and nonce update. Internal cache layout, journal prefix length, crash durability, authentication, precompiles, further calls, creation, self-destruction and concurrent execution remain outside this result.
