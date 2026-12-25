# From a fresh block to a write request

The [import gate](ImportGate.lean) combines the checks on the ordinary
fresh-block path. It starts with an ordered header result from the
[iterator](../iteration/README.md), applies the [body validator](../validation/README.md),
checks interruption, the banned-hash list and parent-state opening, and
runs the [processor](../processor/README.md). A successful processor passes
its actual receipt list and gas total into post-state validation. The same
list supplies both the receipt root and the bloom.

For arbitrary finite transaction lists, `writeIff` characterizes exactly
when this path reaches either writer. It specifies the receipts, logs and
gas from the input entries. The active header rule requires every one of
the seven tree and lookup fields to match. On the inactive rule, every
field must be absent. `atCursor` covers both a fresh header result and one
cached by a prior peek.

[Publication](ImportPublish.lean) connects the two choices to the
[head selection model](../publication/README.md). Storing a block alone
does not publish a head. Canonical and side outcomes require a successful
write and the corresponding fork decision. A reorganization can produce
its own notices. The ordinary loop defers the batch head notice.

[ImportBatch](ImportBatch.lean) proves that a fresh batch which takes
this path reports exactly the prefix of successful calls, stopping at
the first error. A failing writer may already have persisted data. A
prefix of successful calls is not a database rollback guarantee.

## Correspondence and replay

Run `scripts/check-protocol.sh --imports` from the repository root.
For offline replay, pass a local node repository as the final argument.
The runner builds the prerequisite packages and checks the source of
each imported object in the same fresh directory.

* [The Go projection](project.go) recognizes the selected loop and
  generates the receipt, gas and writer routing expressions. The
  source digest also covers paths outside this projection.
* [The compiled overlay](record_test.go) runs 62 public import calls on
  fresh in-memory chains. It compares return values, validator,
  processor and finalizer call counts, stored blocks and final height.
  Cases include failure at each of three batch positions, individual
  tree fields, and the single-block call without setting the head.
  The header engine supplies fixture decisions and no reward. A separate
  nonempty Lean case checks receipt, gas and log forwarding.
* Three edited Go inputs must be refused by the extractor. Three
  other edits must change the generated Lean program and fail the
  nonempty case. The kernel also rejects eight false claims.

The model assumes the observed consensus result, parent links,
transaction metadata, helper and handler outcomes, receipt and state
functions, and database behavior. Presence checks use the selected
RandomX rules. This scope excludes known blocks, deferred or pruned
imports, process crashes, prefetch behavior and concurrent interference.
It does not prove the compiler or cryptographic primitives.
