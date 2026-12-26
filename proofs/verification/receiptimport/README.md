# Importing receipts for an existing header chain

[ReceiptImportComplete](ReceiptImportComplete.lean) proves the ordered result
of `BlockChain.InsertReceiptChain` for arbitrary finite inputs. With validated
inputs, positive live byte increments and **success of both
writers**, `Ghost.ReceiptImport.completeImport` gives

```text
freezer input ++ ignored prefix ++ acknowledged live pairs
    = optional genesis pair ++ original block and receipt pairs
```

The same theorem identifies the published snap heads, in order. A successful
ancient writer publishes its last block. A live writer may return successfully
without advancing the snap head. A nil error from the outer call alone is
insufficient for this result because it can also mean interruption.

## What the proofs cover

- [Input](ReceiptImportInput.lean) pairs equal indices, including the
  downloader's construction of both slices. An empty call succeeds. A short
  receipt list identifies the first missing group before block validation.
  Extra groups are unused. An absent block, bad link, absent transaction or
  blob sidecar stops the call before storage.
- [Splitting](ReceiptImportSplit.lean) proves that validated heights increase
  strictly. A link from the maximum height to zero fails validation. The
  counter therefore identifies a single ancient prefix through the limit.
  Slicing both inputs at that index preserves the original pairs in order.
- [Cold storage](ReceiptImportCold.lean) and [the ancient writer](ReceiptImportAncient.lean)
  cover optional genesis insertion, the last header check, ordered freezer
  rows, cumulative difficulty, sync, head selection, truncation and cleanup.
  The first row uses the supplied total difficulty. Each later row adds
  its own difficulty. The genesis write can precede failure on a missing
  last header or missing first total difficulty.
  On a refused head the writer requests truncation to the previous snap
  height plus one modulo `2^64` and returns the side-chain error even if
  truncation fails. Successful truncation leaves the smaller of the old
  count and the request. After acceptance the cleanup batch preserves
  canonical number mappings and deletes other header mappings returned
  by the range scan. Cleanup failure occurs after publication.
- [Head selection](ReceiptImportHead.lean) follows lock acquisition,
  current header height, the fork choice response, the fast head marker,
  snap cache, gauge and unlock. The previous snap read for rollback is a
  distinct observation from the snap passed to fork choice.
- [Batches](ReceiptImportBatch.lean) and [the live loop](ReceiptImportLive.lean)
  check interruption before header availability and skip only a leading
  run of known blocks. From the first gap onward each body precedes its
  receipt group. A batch at or over 102,400 bytes is written and reset
  after acknowledgement. A nonempty final partial batch is written
  without reset. On failure acknowledged pairs form a prefix of staged
  pairs. Unflushed writes have no acknowledgement.
- [Outcomes](ReceiptImportOutcome.lean) distinguishes the exact interruption
  sentinel from a wrapped error. After validation, a nonzero return index
  identifies a missing header in the **original batch**. For an ancient
  error this is the last index of the prefix. For a live error this is the
  prefix length plus the position in the live slice.
- [Complete call](ReceiptImportComplete.lean) proves the returned index is
  in bounds for a nonempty block list, including early validation errors
  and a short receipt list.

## Assumptions and correspondence

Present blocks and transactions have initialized, stable Go values. Block
heights and snapshot numbers fit `uint64`. Difficulties are nonnegative.
Hash labels preserve equality. The model treats
receipts as ordered labels. It assumes normal serialization, staging and
marker writes, additive batch sizes without integer overflow and normal
return of the selected helpers. Header and body presence, stop checks,
the count returned by `Ancients` (whose error is ignored), scanned hashes,
lock and fork choice responses and writer errors are supplied observations.

A freeze action describes one requested list. Backend failure can interrupt
a physical append partway through that list. Cleanup similarly describes
the batch requested. Acknowledgement denotes a successful return. These
proofs do not establish crash recovery, database atomicity, behavior on
critical exits or other malformed inputs, concurrent interleavings, fork choice
correctness, header validity, receipt metadata or consensus validity.

[project.go](project.go) checks selected Go syntax trees and emits the
Lean layout. It translates constants, comparisons, the live return index,
the rollback target and the order of freezer and cleanup calls. It checks the surrounding
statements against the supported forms. This translation and the mapping of
helper calls to observations are reviewed assumptions. The Lean kernel
checks the resulting model. The overlay in [record_test.go](record_test.go)
runs the original Go method on a memory database and a temporary freezer.
It checks 64 cases including raw group readback after failures, snap marker
and cache agreement, freezer count, write order and selected boundary
sizes. The fixtures override selected byte counts, fork choice inputs and
storage responses. [Cases](ReceiptImportCases.lean) checks these observations
against the model.

## Running the checks

From this directory with the pinned Go and Lean tools available, use a
separate output directory. No sibling proof artifacts are required.

```sh
python3 -B project.py "$node" "$out"
python3 -B check.py "$out"
```

The first command checks 15 file pins, regenerates the layout and
observations, rejects 58 unsupported source changes and translates 10
controlled changes. The second checks the 120 named results and their
axiom reports. It requires rejection of 48 false statements and of both
a theorem proof and a previously proved concrete example for every changed
projection.
