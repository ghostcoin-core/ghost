# Block iteration and sender scheduling

This package checks how ordered header results reach the block iterator
in the pinned Ghost node. It covers the iterator methods in
`core/blockchain_insert.go`, the initial wiring in `BlockChain.insertChain`,
`BlockChain.recoverSendersAfterHeaders` and the sender task loops in
`core/sender_cacher.go`.

## Proved properties

- [IterationStep](IterationStep.lean) proves that `next` propagates a
  header failure unchanged. A clean header triggers one body check and
  returns its result. Import `IterationStep` for `Ghost.Iteration.stepPasses`
  and `Ghost.Iteration.bodyCalledIff` with any body validator.
- [IterationCache](IterationCache.lean) proves that `peek` caches only the
  header result, even on success. A repeated peek reads the same entry.
  The proofs cover `previous`, `current`, `first` on nonempty batches,
  `processed` and `remaining`. The model uses the Go index plus one.
  On a batch of length `n`, the initial offset is zero. After advancing
  past the end it stays at `n + 1`, with no current header and the last
  header available as previous.
- [IterationTrace](IterationTrace.lean) proves that every finite sequence
  of peeks and advances on a complete stream gives the answers and final
  cache of an independent specification indexing the block and header
  result pairs directly.
- [IterationForward](IterationForward.lean) proves that the worker forwards
  each selected result in order, including errors and nil results. A clean
  header with a nonempty transaction list triggers one recovery request
  before the worker publishes that result. The output buffer fits every
  publication even if the iterator never drains it. Each transaction in
  a scheduled batch belongs to exactly one task and one turn of its loop.
- [IterationPrefix](IterationPrefix.lean) proves that an iterator can read
  the entire forwarded prefix with any fixed number of peeks per block
  followed by one advance. If forwarding ends early, an extra read
  remains pending. End of batch is a separate, completed reply.

## Source checks and test coverage

[project.py](project.py) verifies seven Go source digests.
[project.go](project.go) uses the Go parser to check the supported syntax,
call order, channel operations and signer arguments. It translates the
supported branches, comparisons and scheduling operations into
[IterationLayout](IterationLayout.lean). The runner requires a byte match
for this projection and [IterationRows](IterationRows.lean).

The [Go test overlay](record_test.go) compares the actual iterator with
a random-access oracle across all header and body success or failure
patterns for zero through four blocks and all seven-call sequences of
`peek` and `next`. That gives 43,648 traces with 305,536 operations.
[IterationCases](IterationCases.lean) replays six iterator examples and
six scheduling runs recorded on synthetic blocks. The scheduling runs
control input delivery and check the queued signer, transaction slices
and stride. A separate test runs the real worker loop synchronously with
a recording signer for one through eight threads and zero through 128
transactions. These tests do not mine blocks or verify signatures.

Run from the repository root in the [verification environment](../README.md).

```sh
work=$(mktemp -d)
python3 -B proofs/verification/iteration/project.py /path/to/ghost-node "$work/iteration"
python3 -B proofs/verification/iteration/check.py "$work/iteration"
```

[check.py](check.py) builds the modules with warnings treated as errors,
checks the expected theorem names and standard Lean axiom dependencies
and requires 19 false statements to fail. Of 21 changes to scratch copies
of the Go sources, the parser must reject 20. The remaining change permits
recovery for empty blocks. It must change the projection and break the
eligibility and empty-block proofs on a fresh build.

## Assumptions and limits

The source translation and Go runtime remain trusted. The proofs assume
a contiguous batch of immutable, non-nil blocks, a single iterator caller,
positive worker count and Go arithmetic within the signed integer range.
Each block label can include its position and signing context. The body
validator supplies a result per label. Header correctness, signature
validity, body validation internals, later insertion and finality are
outside these claims.

The header channel must supply one ordered result per requested block
without premature closure. The Go receive does not test for closure.
The forwarding channel stays open. A pending operation has no modeled
return value or observable intermediate state. When stop and input are
both ready, either select arm can win. The model counts actual receives
before stop wins or the batch finishes.

The caller invokes the stop function once and waits for the forwarding
goroutine. Termination requires progress by the scheduler, input or stop
availability, workers draining queued tasks and terminating calls. The
proofs describe queuing order. Sender computation may still be in flight
during body validation, and concurrent workers can finish in any order.
