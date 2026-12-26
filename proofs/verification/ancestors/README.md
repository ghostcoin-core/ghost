# Ancestor recovery and side-chain insertion

This package verifies the parent walks, replay order, batch boundaries
and return values of `recoverAncestors` and `insertSideChain` in the pinned
node's `core/blockchain.go`. It also checks the call and write order in
`writeBlockWithoutState`. [AncestorBridge](AncestorBridge.lean) feeds the
two outcomes back into the [routing switch](../routing/RoutingDispatch.lean)
and connects that switch to the known-block prefix.

## What Lean proves

- [AncestorWalk](AncestorWalk.lean) characterizes the nearest usable
  state in a finite, newest-first path. The pending prefix contains only
  unavailable, unrecoverable entries. Recovery of a restorable state
  terminates the search even on failure. The detached walk checks for
  interruption after each parent lookup.
- [AncestorReplay](AncestorReplay.lean) proves oldest-first detached
  replay. Each request has one block, seal checks off and head updates
  off. The last request uses the supplied tip. A failed import returns
  the failed block's parent hash. On linked paths that hash identifies
  the preceding successful block when there is one. Missing parents,
  failed restoration and interruption return the zero hash. Success
  returns the supplied tip hash.
- [AncestorSide](AncestorSide.lean) checks the ordered prefix of
  pruned-ancestor matches, including wrapped errors. A matching canonical
  hash reuses stored total difficulty. A different hash with the same
  canonical root stops the scan. For other blocks the node adds difficulty
  and requests a write only for a missing block. The scan tracks the
  latest non-reused block for fork choice, defaulting to the first block.
  The header walk starts at the last visited block instead.
- [AncestorBatch](AncestorBatch.lean) proves that splitting any finite
  workload preserves its order and contents. Every batch is nonempty
  and contains at most 2,048 blocks. A flush occurs on the first block
  that brings the count to 2,048 or the 64-bit byte counter above 64 MiB.
  The count and byte guards are evaluated after the append. The final
  block can push a batch over 64 MiB. Addition wraps modulo 2⁶⁴.
- [AncestorSend](AncestorSend.lean) proves that the node submits a prefix
  of that workload, with seal checks off and head updates on. Reaching
  the final segment submits the entire sequence in order. Heavy segment
  failure returns index zero with the error. A stop after successful
  heavy import returns zero and nil. A final partial segment passes
  through both values returned by the recursive call.

The caller returns the side helper's entire result. For detached recovery
it retains the iterator index and returns the helper's error. The helper's
hash remains part of its own trace.

## Source correspondence

[project.py](project.py) verifies the routing source pins plus state and
trie database sources. [project.go](project.go) parses the three helper
bodies, checks their supported control flow, comparisons, index operations,
call arguments and returns, then emits [AncestorLayout](AncestorLayout.lean).

[record_test.go](record_test.go) exercises the unmodified helper methods
in nine in-memory cases using synthetic blocks and supplied verification
outcomes. A second overlay compiles the extracted helper bodies against
a recording receiver. Only the receiver type and the block-size read
are replaced, allowing controlled size, state, fork and import observations.
[AncestorCases](AncestorCases.lean) compares 12 detached and 19 side-chain
traces, including the order of state checks, lookups, writes, fork decisions,
submissions and return values. Five longer Go runs check 2,047, 2,048,
2,049, 4,096 and 4,097 blocks. The tests do not mine or contact peers.

Run both packages in the same fresh verification directory so the
ancestor checks can use the just-checked routing modules and fixtures.

```sh
work=$(mktemp -d)
for pkg in routing ancestors; do
  python3 -B "proofs/verification/$pkg/project.py" /path/to/ghost-node "$work/$pkg" || exit 1
  python3 -B "proofs/verification/$pkg/check.py" "$work/$pkg" || exit 1
done
```

[check.py](check.py) checks the expected theorem names and their standard
Lean axiom dependencies. It requires 24 deliberately false statements to
fail. Of 31 changes to disposable Go copies, 27 must fail parsing or
structural checks. The remaining four must produce changed Lean modules
and break the applicable proofs for the count, bytes, height and head
update rules.

## Assumptions

The source translator, checked routing artifacts and Go runtime remain
trusted. The proofs assume the caller's chain lock, valid contiguous
blocks, finite parent paths, consistent hash and height lookups, available
full blocks for replay, nonnegative difficulties, a parent total difficulty
when required and Go indices within range. Database batch writes must
return normally. The model does not describe a fatal database error.

State availability, recovery results, fork choice, block sizes, stop
observations and recursive import outcomes are inputs. A recorded write
represents a block and total-difficulty batch. These checks establish
request and return order. They do not prove database durability, successful
state materialization, recursion termination or consensus finality.
