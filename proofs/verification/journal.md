# What survives a failed call?

A reveal can start changing the tree and still return an error. On a
retry, a holder needs the original coin or data right back. A recipient
also needs a receipt for the action that actually survived. This check
follows the ordinary coin and data paths through both questions.

Run `scripts/check-spend-once.sh --openings`. The [opening guide](openings.md)
lists the source revisions, tools, offline inputs and trust assumptions.
The check builds temporary projections and runs outside the node.

## What the node does on an error

[The source projection](project-journal.go) reads the pinned Go syntax
trees. It records the order of the updates after each snapshot and the
actual return or undo continuation of the fallible calls. It also checks
the state journal, transaction dispatch and receipt fields against the
expected source. A digest change requires reviewing the projection.

| Operation | Fallible phases in the snapshot | Final steps after the checks pass |
| --- | --- | --- |
| Coin commit | Append, location, total in | Log the commit and debit the sender |
| Data commit | Append, location, total in | Debit the sender and log the commit |
| Coin reveal | Append, location, global position, mark, total out | Pay the recipient and tip, then log |
| Data release or revocation | Mark, total out | Pay the tip and log the decision |

An error from the initial append returns directly. Its preparation
must make no visible change on failure. Every later fallible phase
has an undo path. The coin reveal uses a local helper for that path.
The negative control in [the runner](check-openings.py) changes the
total-out failure to a direct return on a temporary copy after source
checks. Lean must reject the resulting program.

[Journal](Journal.lean) projects performed storage writes, balances,
nonce and account presence, and per-transaction logs with their global
indices. A snapshot identifies an earlier journal length. Reversal
restores previous words and removes new logs in reverse order.
`rollback` covers arbitrary finite sequences, including repeated writes
to one key. `nested` handles an inner failure followed by a retry
and an outer rollback. Snapshot identifiers must be valid and the
journal must still exist. Finalization clears the node's journal.

[Execution](Execution.lean) applies those lemmas to
[the four programs](ExecutionStep.lean). For arbitrary writes on the
successful phases, `allOrNone` proves that a normal error returns the
starting frame and success applies all the writes. `resolved` covers
discarding a success while the outer snapshot remains valid. A native
reveal error invalidates block execution. This model can record a failed
trial before retrying, without including a failed transaction in a valid
block.

## Which calls can leave an effect?

[Calls](Calls.lean) reads the physical account and marker before running
the reveal. It performs the marker and log writes inside the snapshot.
[Isolation](Isolation.lean) allows arbitrary additional changes to
unwatched storage, balances, presence and nonce. The writes must avoid
the watched marker keys and leave the log alone. The tree and total
addresses are distinct from the marker accounts. For metadata in a
marker account, separation of the physical storage keys remains an
assumption.

[CallHistory](CallHistory.lean) follows any finite sequence of checked
ordinary calls, including failed trials and discarded successes.

- `journalOnce` and `journalCommitment` give the one-use result for the
  opening and, with binding, for the commitment. The proof derives
  preservation of a used slot for this call language.
- `usedExactly` relates a previously free watched key in the resulting
  store to the actual list of retained uses. `emittedLogs` reconstructs
  the log lists and the next global index from the same calls.
- `journalBudget` bounds what those uses can draw from an input. The
  journal projection alone does not establish the individual balances
  credited by quiet writes. The [balance check](funds.md) adds an
  ordered projection of those writes.
- [Notices](Notices.lean) proves that retained coin and data outcomes
  have matching events and that a release and a revocation cannot
  both appear for the same input.

[JournalCases](JournalCases.lean) exercises an error after marking,
a discarded success, a retained success and a repeat. These examples
omit unrelated edits. The node tests separately run real state updates
and compare retry with uninterrupted execution.

## What a receipt authenticates

[Receipt](Receipt.lean) reconstructs the log payload. The exact fields
identify the payment or data decision. [ReceiptEncoding](ReceiptEncoding.lean)
places that log in the typed success receipt with supplied bloom and
event topic. For a single ordinary reveal at index zero, `rootNotice`
proves that two such receipts under one root agree on the outcome,
given binding for the two encoded trie inputs. This case uses a
four-byte cumulative gas value and one log. The proof neither chooses
a header nor establishes the transaction's inclusion. The separate
[inclusion check](inclusion.md) covers ordinary reveals at other
positions with both transaction and receipt proofs.

[The samples](node-receipts.txt) contain the case name, receipt root
and encoded receipt in the order of [the opening samples](node-cases.txt).
[ReceiptCases](ReceiptCases.lean) reconstructs each entire receipt and
the exact input to the root hash. [The Rust projection](project-cases.rs)
checks the topic and hashing with the library on both revisions. This
tests interoperability. Primitive security and verifier soundness remain
assumptions.

The node tests on
`06a1b88fec61b1a5d90701ea97839a7b03e9abac` rebuild the
transaction and receipt tries for the isolated blocks. For each position
they use `ReceiptAt` to verify both paths against the selected header.
The transaction hash in receipt metadata is absent from the encoded
receipt. A verifier needs the transaction at that same position too.
Run the two fixture commands in the [opening guide](openings.md) on that
node revision. For each single-reveal block, the two byte columns are
`block.ReceiptHash()` and `receipts.EncodeIndex(0, buffer)` in hex.

## Limits

The programs model the checked ordering and normal error paths. They
assume that a phase that fails during preparation has made no writes,
successful edits describe the real writes, and the account objects and
snapshot history are coherent. A panic, interrupted persistence,
replacement or destruction of an account, unmodeled state fields,
other execution paths and inconsistent storage reads are outside this
result. So are compiler correctness, consensus and finality.
