# Journal entries for CALL and STATICCALL

Use the pinned node, Lean 4.24.0 and a fresh build directory.

```sh
python3 -B project.py "$NODE" "$BUILD/vmrevisions"
python3 -B check.py "$BUILD/vmrevisions"
```

This stage runs independently or reuses matching checked objects from [vmstateful](../vmstateful/README.md) and [vmshared](../vmshared/README.md) in the same trusted build. The checker verifies source matches and rebuilds missing dependencies. The [projector](project.go) adds the transaction prefix and tracer ordering to the existing VM, storage, fee and rollback checks.

## Results

The [model](RevisionModel.lean) uses the existing stateful replay for a public message to a contract that makes a single funded invocation of a different nonempty contract. It derives a journal from the replay's edits. No new instruction interpreter or call result is supplied.

* [Preparation](RevisionSeed.lean) accounts for the gas purchase and sender nonce before the first snapshot. Both entries survive a parent failure. The fixture makes no outer value transfer.
* [CALL](RevisionPayment.lean) warms the destination before the child snapshot. A nonzero transfer adds two entries after that snapshot with the caller and recipient balances before the transfer. A failed child undoes both and all its own edits. The parent's earlier edits and target warming remain.
* STATICCALL adds no balance entries for this nonempty target. The [local walk](RevisionLocal.lean) covers the read-only write guard including effects from a storage gas quote. A successful read can retain slot warming. A failed write drops the child's new access and refund entries.
* [Saved positions](RevisionCursors.lean) derive all live identifiers and absolute journal indices, including an arbitrary earlier prefix. [Execution](RevisionExecution.lean) connects seven consecutive databases through the [nested executor](../vmcalls/CallJournal.lean) and [extracted revision search and undo loop](../rollback/Snapshot.lean). A failed parent removes its own revision and any surviving child revision. The next ID advances twice.
* The [account counter invariant](RevisionCursors.lean) and [checkpoint proof](RevisionDirty.lean) establish that each account's change count equals the number of remaining entries that mark it. This holds for arbitrary successful executions of the journal operations, including nested rollback, given initially matching counts and no out-of-band dirty marks. For the sampled entry types, balance, nonce and persistent storage changes count. Temporary storage, log, refund and access entries do not.
* [Correspondence](RevisionEvidence.lean) ties the same replay to the earlier gas, receipt, log, state and commit readback evidence. The child callback reports success exactly when the attempted and returned journal observations coincide. The receipt reports success exactly when the last parent dispatch and parent exit observations coincide. The live revision distinguishes a failed read-only child even if no entry was appended.

## Evidence and limits

A [test-only overlay](record_test.go) wraps the stateful tracer and checks that all 56 prior observations remain byte-identical. It samples the [live journal](journal.go) at parent entry, the CALL or STATICCALL dispatch after dynamic charging, child entry, last child dispatch, child exit, last parent dispatch and parent exit before transaction fee settlement. The dispatch callbacks observe the state before the handler or during deferred error reporting. Equality to the attempted journal at those points is checked for this corpus.

The [kernel comparisons](RevisionChecks.lean) check each execution and its journal together using the original predicates. Each group of eight transactions is split into two batches of four to limit peak memory. `checkedSegments` proves that passing both parts establishes both predicates on the entire group for any split position. The [independent stateful comparisons](../vmstateful/StatefulChecks.lean) still run in their own stage.

The samples cover all 392 ordered observations, including entry payloads, snapshot positions and the sender, caller and target counters. The 39 CALL and 17 STATICCALL executions include 31 value transfers, 26 child rollbacks and nine parent rollbacks. Five successful children are discarded by the parent. The runners also check 24 source alterations, four changed entry-owner projections on append and undo, and 92 false claims.

The theorems concern the executable Lean model. Source guards and finite compiled comparisons provide evidence about the pinned Go code. They do not establish general Go equivalence. The stateful profile assumes consistent initial data, distinct accounts, ordinary launch rules, sufficient allocation, successful database calls and no external cancellation. Identities are opaque. Authentication, native and frozen paths, explicit dirty marks, empty-account touches, further invocations, creation, destruction, concurrent access and crash durability remain outside this comparison.
