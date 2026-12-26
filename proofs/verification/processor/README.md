# Processing a block in transaction order

The [dispatcher](ProcessorStep.lean) connects the routes selected by the Go
syntax tree of `StateProcessor.Process` to the [transaction type gate](../txgate/TypeGate.lean).
It covers coin, data and policy reveals, policy actions, bundles, public
roots, binding transactions, account messages and refused types. Each
native route requires a chain before setting the transaction context.
An account route requires successful message conversion first. A public
root scans the suffix after setting the context. A second root there
stops the scan before the first root handler is called.

## Results for arbitrary finite blocks

- [ProcessorRun](ProcessorRun.lean) proves that on success every transaction
  is checked and dispatched in order, the returned receipt list has one
  element per transaction, and the block log list concatenates the logs of
  every receipt except the public root in order. The result carries the
  last observed cumulative gas, or zero for an empty block. The consensus
  engine finalizes once.
- A transaction error stops the loop at that index. A scan can read later
  transactions without executing them. Every error returns empty receipt
  and log lists and zero gas, with no finalization. An EVM revert with a
  returned receipt and no handler error still advances the loop.
- [ProcessorPairing](ProcessorPairing.lean) proves a necessary and sufficient
  condition for success in `processIff`. All route and handler checks pass,
  withdrawals are empty or enabled by time or height, and the ordered
  projection to roots and bindings is either empty or one root followed by
  exactly its nonempty list of bindings. Their values must agree both with
  the list reconstructed on the root's state and with the values checked
  at each binding transaction. Other transaction types may be interleaved.
- [ProcessorBindings](ProcessorBindings.lean) relates the checked binding
  slice and its next index to that cursor. A nil slice denotes no root.
  A successful installation stores a nonempty slice. Each consumed binding
  advances exactly one position within its length. The representation
  preserves both refusal and continuation at each step. `storeProcessExact`
  gives equality of the entire report for every finite transaction list,
  including finalization and the first error.
- [ProcessorOutcome](ProcessorOutcome.lean) proves the unconsumed count
  equals the number of bindings left in the suffix after each successful
  step from an aligned cursor. Starting with the empty cursor, a count
  mismatch cannot first appear at the final check. The withdrawal error
  occurs exactly when the transaction checks and pairing succeeded but
  the withdrawal gate failed.

## Reproduction

Use the [verification environment](../README.md) with the selected node.

```sh
work=$(mktemp -d)
python3 -B proofs/verification/processor/project.py /path/to/ghost-node "$work/processor"
python3 -B proofs/verification/processor/check.py "$work/processor"
```

[project.py](project.py) reuses the transaction gate projection and source
pins. [project.go](project.go) checks a restricted Go grammar for the loop,
error exits, handler arguments, context updates, appends, binding helpers
and finalization. It emits [the Lean projection](ProcessorLayout.lean).
Twenty-seven changes to scratch copies must be detected even after checking
the source hashes. One produces a changed public-root log branch against
which the dispatch proof must fail.

[record_test.go](record_test.go) runs the unmodified Go processor under a
test overlay with an in-memory state database, the node's test public-root
verifier and a counting engine. [ProcessorCases](ProcessorCases.lean)
compares 26 [observations](ProcessorRows.lean) against independent
[fixtures](ProcessorFixtures.lean). These include signed account transfers,
a reverting contract, interleaved binding transactions, reversed or missing
bindings and refused transactions on each native route. Each observation
records the failure index or block error, receipt indices, types and
statuses, log transaction indices and topics, gas, last context and
finalization count. A separate synthetic case checks all successful
routes together, including repeated equal bindings and height activation.
[check.py](check.py) also checks the declared kernel results and rejects
15 false claims.

## Boundaries

The theorem is about the extracted control flow and its Lean interpreter.
It assumes well-formed Go objects, agreement between concrete transaction
types and their bytes, stable ordered slices, successful setup including
the fork prelude, and calls that return normally. The extractor and
observation bridge remain trusted. The syntax checks include the private
transaction envelope, the capped proof view and the copy sites for the
public APIs. Go tests exercise mutation and retention. The Lean theorem
assumes Go slice allocation and copying behave as specified. Receipt, log and binding labels preserve
equality. The model takes message conversion, state-dependent checks,
handler outcomes and cumulative gas observations as inputs. It does not
prove the internals of the handlers, gas arithmetic, proof verification,
EVM execution, state rollback, consensus rewards, persistence or the Go
compiler. The recorder exercises successful account, binding and root
paths. Its reveal, action and bundle fixtures exercise rejection.
