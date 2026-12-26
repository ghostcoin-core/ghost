# Sibling CALL and STATICCALL executions

From this directory, run the checks with Lean 4.24.0, the pinned node checkout and a fresh build directory.

```sh
python3 -B project.py "$NODE" "$BUILD/vmsiblings"
python3 -B check.py "$BUILD/vmsiblings"
```

Run after [vmrevisions](../vmrevisions/README.md) to reuse checked prerequisites in a trusted build. The checker compares their sources and rebuilds missing modules. It uses the existing fee, intrinsic, rollback, stack, memory, call, frame, stateful, shared and journal stages. The projector reruns the earlier compiled stateful and journal observations.

## The invariant

One ordinary parent can call the same distinct nonempty contract any finite number of times. Every selected CALL has zero value. The [replay](SiblingReplay.lean) reuses the existing [local instruction walk](../vmstateful/StatefulWalk.lean) between invocations and inside the child. The walk covers 132 defined rows and 110 invalid rows. Each invocation must pass the actual stack, debit, target and dispatch checks in the projection. The witnesses specify instruction counts before each call, before each child halt and before the final parent halt. [Uniqueness](SiblingUnique.lean) rules out a different accepted sequence for the same inputs.

* [Slot accounting](SiblingSlots.lean) retains original and current values across repeated visits for every key. The two accounts share a single refund counter. Switching contexts preserves the contribution of each account's pending clears and reserves. Child memory, stack and return data start fresh.
* [State and warmth](SiblingWarm.lean) persist across successful calls. STATICCALL can warm a key and cannot retain a write. After any child failure, the parent keeps the newly warmed target address and all earlier state. A key warmed only inside a failed child can be cold again. Every later sibling pays for a warm target. [Retention](SiblingRetention.lean) proves that all later siblings see the warm keys left by each successful child. Its persistent and transient words survive an arbitrary suffix of static or failed calls. The parent outcome selects between those words and the initial values.
* [Instruction dispatch](SiblingDispatch.lean) feeds the original VM handler the entire ordered list of computed child outcomes. At each call it consumes the matching outcome, sets the flag and resumes with the exact program counter, stack, memory, response and gas. [Journal execution](SiblingObservation.lean) handles the corresponding state changes using the projected snapshot, search and undo rules.
* [Revision positions](SiblingRevisions.lean) include the pre-existing journal prefix, the parent snapshot and each surviving child's absolute index. Failed calls leave gaps in the IDs. A failed parent restores the original journal and live revisions even after successful children. The next ID advances for the parent and every entered child.
* [Gas](SiblingGas.lean) accounts for the net debit and the actual child charges exactly once. REVERT returns unused gas. An exception consumes the remaining grant. The combined parent and child dispatch count, plus 98 per call and final unused gas, is bounded by the initial execution gas plus one. [Log routing](SiblingLogs.lean) assigns each retained ordinal to the correct emitter, even when later siblings reuse discarded ordinals.

## Compiled evidence and limits

The [test overlay](record_test.go) executes eight synthetic public transactions through the Go processor. It records 594 parent and 985 child dispatches. Of 30 children, 22 are CALL and eight are STATICCALL. There are 22 successes, four reverts and four exceptions. Cases include repeated writes and reads, clearing and restoring the same word, a forbidden static write, a short grant, parent REVERT and a parent invalid instruction.

[Kernel checks](SiblingChecks.lean) compare traces, callbacks, memory, child entry and exit snapshots, [live revisions and change counts](revision.go), logs, receipt fields, balances and storage read back after commit and reopen. Storage samples cover keys 0, 1 and 2 on each contract. [Correspondence](SiblingEvidence.lean) connects those observations to one replay, nested database execution and public fee settlement. The runner checks 91 theorem names and axiom reports, 26 altered method bodies, four changed storage charges and 63 deliberately false claims.

These proofs concern accepted executions of the Lean projection. The [source checks](project.go) and finite compiled observations give evidence about the pinned node. General Go equivalence remains unproved. The profile assumes consistent account and launch inputs, ordinary non-native and non-frozen calls, distinct accounts, sufficient allocation, bounded machine integers, no external cancellation or explicit dirty marks and successful database operations. Identities are opaque. Additional call depth, variable targets, value transfers, empty accounts, creation, destruction, authentication, concurrent execution and crash durability are outside this comparison. The test reopens in-memory state.
