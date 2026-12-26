# One stateful CALL or STATICCALL through public receipt settlement

Use the pinned node checkout, Lean 4.24.0 and a fresh build directory. From this directory run

```sh
python3 -B project.py "$NODE" "$BUILD/vmstateful"
python3 -B check.py "$BUILD/vmstateful"
```

A shared build can run this stage after [vmflow](../vmflow/README.md), using the same checked prerequisites. The checker reuses matching source and compiled objects from trusted fresh sibling stages or builds the missing dependencies. It does not need the creation package.

## Scope

A zero-value public transaction enters an existing, mutable contract. It makes one funded ordinary CALL or STATICCALL to another existing, nonempty contract. CALL can transfer value. The caller can mutate state before and after that instruction. Both contracts can revert or fail. The input supplies committed words and the initial access list for each contract. It supplies no child output, gas credit, state change or log.

[StatefulWalk](StatefulWalk.lean) defines the exact instruction subset allowed outside the call. It allows 132 defined instructions and the 110 invalid rows. The selection includes local stack, arithmetic, control flow, data, context and memory operations, persistent and transient storage, logs and termination. The other 14 rows cover origin and self-balance queries, external account reads, hashing, host dispatch and self-destruction. The one external instruction is handled at the call boundary. An accepted replay ends at the first halt on each path. It must reach the call with the right opcode, stack and gas checks, target, policy result and dispatch. A trace outside the profile can return `none`. The theorem requires successful replay, including cases where the modeled execution itself failed.

## Results

* `replayUnique` proves that changing any of the three supplied cut lengths cannot select a different replay. `replayed` supplies the invariants at every boundary. `parentStep` identifies the computed child result with the [CALL dispatch](../vmflow/FlowBranch.lean), including the input, flag, output copy, returndata, gas and stack.
* `localRows` checks that the selected opcodes match the local handlers. `callerBoundary` and `childBoundary` rule out instruction events inside PUSH payloads, including on loops. `childFault` and `parentFault` identify the rejected jump at the last event and the respective gas, data and rollback consequences. For a funded PUSH1 and JUMPI immediately following the call, `continuation` proves that child success selects the destination, failure skips it, and the two instructions cost 13 gas before any exceptional forfeiture.
* `invisible`, `storeParked` and `switched` separate a transaction-wide refund counter from per-account storage. The [refund invariant](../vmcalls/CallStorage.lean) needs both accounts' cleared-slot credits and reserves, even between two writes to the same numbered slot in different accounts. Hidden accounting entries follow the first match for key zero. No read can expose them. `enterCounter` and `leaveCounter` preserve the invariant across the call without resetting that counter.
* `staticChild` proves that both success and failure leave the child's storage and transient words at their initial values, transfer nothing and preserve the parent's refund counter and logs. Slot warming on a successful read is visible. A static writer that passes its stack and pricing checks halts with the separate protection flag and forfeits its gas. Unfunded writes and stack faults precede this check.
* `charge` counts one cost per dispatch across both frames. It adds the child charges to the call overhead after accounting for any value stipend. `combinedBound` bounds both traces together, including the invocation and both terminal instructions. `publicAccount` links this to intrinsic cost, the transaction refund cap, cumulative gas, payer, block pool and fee split. `movedFits` conserves the two contract balances.
* `receiptJournal` derives the [rollback work](../vmcalls/CallJournal.lean) from the actual replay. It verifies all storage keys, per-key access and transient state, target warming, refund and published logs. `failedChild` leaves the caller's target warming outside the child snapshot. `rollbackBoth` covers an enclosing failure even after a successful child. `orderedLogs`, `emittedByChild` and `logReferences` track the child interval, transaction metadata and global log indices through both snapshots.
* `database` connects projected journal execution at entry, child exit and parent exit to the observed samples, including the balances and persistent words sampled again after commit and reopen. It requires matching initial ledger and program projections. The general readback proof covers arbitrary slot keys. The comparisons sample keys 0, 1 and 2 on both accounts.

## Compiled comparison and limits

[The Go overlay](record_test.go) runs 56 synthetic public messages through the node's real `applyTransaction` and interpreter. It records 1,793 caller and 671 child dispatches. The child succeeds 30 times, reverts six times and exits exceptionally 20 times, including eight static-write rejections. Five successful children are later discarded. A preceding transaction's log and a subsequent log probe check global indexing.

The kernel reduces all 56 comparisons, including the transaction gas and receipt, child callback, first resumed memory and response bytes, three state samples, transient words, slot warmth and committed balance and storage readback. The runner checks the theorem inventory and accepted axioms. It checks the source projections against altered tables and method bodies and refutes 114 deliberately false claims.

The proofs are about the executable Lean projection. The [source checker](project.go) verifies selected Go bodies, ordering and the active writer rows on top of the existing VM, gas and rollback projections. The finite compiled comparisons supplement those checks. This provides no general compiler equivalence or chain-wide guarantee.

The profile assumes consistent entry observations, ordinary launch rules, distinct sender, caller, child and beneficiary, non-native and non-frozen execution, no external cancellation, sufficient allocation and successful database operations. Slot labels and transaction and block identities are opaque. The proof covers visible state, abstracting internal edit counts and zero-value touches of nonempty accounts. The compiled test reopens an in-memory backend. Crash durability, authentication, native contracts, precompiles, further calls, shared-storage execution, creation, self-destruction and concurrent execution remain outside this profile.
