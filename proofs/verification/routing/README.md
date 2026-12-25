# Exceptional routes during block import

This package checks the control flow on both sides of the normal processing
loop in `BlockChain.insertChain`, plus `skipBlock` and `addFutureBlock`
in the pinned node's `core/blockchain.go`. The row at index zero is the
first result of `it.next()`. Each subsequent row carries the next block's
error and observations. An empty suffix represents the past-end sentinel.

## Properties

- [RoutingGates](RoutingGates.lean) proves when a known block can skip
  execution. Snapshots may be disabled or already contain the current
  root. Otherwise, skipping requires a nonzero parent root with a missing
  snapshot. The previous iterator header takes precedence over a database
  lookup, even if that header has a zero root.
- [RoutingKnown](RoutingKnown.lean) proves ordered prefix identities for
  ignoring and rewriting known blocks, and exact first-error returns.
  A successful fork decision assigns nil to `err` before breaking into
  reprocessing. Equal skip decisions at the two loop guards imply that
  the second loop never writes. The general model permits snapshot
  observations to change between calls.
- [RoutingDispatch](RoutingDispatch.lean) proves the switch priority
  after those loops. A pruned ancestor routes to `insertSideChain` when
  setting the head. Its entire return pair propagates. Otherwise the node
  uses `recoverAncestors` and returns the current index with that call's
  error. A future result or an unknown ancestor with the **first** block's
  parent queued enters the leading queue. Other errors lacking a known
  match cause removal from the future queue and a bad-block report.
- [RoutingQueue](RoutingQueue.lean) proves the order of attempts and adds
  for arbitrary successful prefixes, termination at the first unrelated
  result or timestamp failure, and the returned index and error. The
  leading queue accepts index zero or an unknown-ancestor match. After
  trimming, a future result alone at a nonzero index makes no attempt.
  The post-loop path instead tries its future block immediately and then
  consumes only unknown-ancestor matches. The local statistics include
  the iterator counters exactly, which can differ from the number of adds.
- The deadline is the 64-bit sum of the Unix clock and 30 seconds. Later
  timestamps fail before the zero-difficulty check. A timely block with
  zero difficulty succeeds without queuing.

## Source and executable checks

[project.py](project.py) pins ten source files. [project.go](project.go)
parses the Go syntax tree, checks control transfers and arguments, and
translates the supported comparisons, predicates and actions into
[RoutingLayout](RoutingLayout.lean). The runner checks this module and the
recorded [RoutingRows](RoutingRows.lean) byte for byte.

[record_test.go](record_test.go) uses an in-memory database, synthetic
blocks and controlled header and body results. The Go test overlay runs
the original statements before and after normal processing in separate
functions to expose the return pair, handoff flag and local statistics.
It also checks future queue order and bad-block records. All 28 front
cases compare against the untouched `insertChain` method on a fresh
database. Two cases request a stop in the body validator to observe a
nonempty handoff without executing a block. Eight tail cases run the
extracted post-loop statements.

[RoutingCases](RoutingCases.lean) compares these 36 outcomes, 288 actual
`skipBlock` calls across nine snapshot views and 32 error combinations,
and 42 clock boundary cases. The clock fixture replaces only the wall
clock read in the extracted helper. Route tests use the actual helper
with timestamps 1 or the maximum 64-bit value, which give deterministic
decisions for the current Unix epoch. The tests do not mine blocks or
contact peers.

Run from the repository root in the [verification environment](../README.md).

```sh
work=$(mktemp -d)
python3 -B proofs/verification/routing/project.py /path/to/ghost-node "$work/routing"
python3 -B proofs/verification/routing/check.py "$work/routing"
```

[check.py](check.py) checks every named theorem and its Lean axiom
dependencies with warnings treated as errors. It requires rejection of
22 false claims. The AST checker rejects 19 unsupported source changes.
Three other changes to scratch copies of the node must translate and
break the respective deadline, queue and routing proofs on a fresh build.

## Assumptions

The translation and Go runtime remain trusted. The model assumes an
ordered contiguous batch, valid block pointers, the caller's chain lock,
terminating helpers, sequential iterator calls and index and statistic
arithmetic fitting Go integers. `errors.Is` observations must be stable
for each error. Independent flags permit wrapped and joined matches,
and an error tag retains identity through the model.

Snapshot and fork-choice results, queue membership, known-block writes
and helper return values are inputs. Events capture requests and control
flow. The proofs do not establish persistence, eviction behavior, parent
recovery internals, side-chain validity, later processing in the normal
loop, deferred notifications or consensus finality.
