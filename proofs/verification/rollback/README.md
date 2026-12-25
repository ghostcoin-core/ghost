# StateDB snapshot isolation

A coin or data commitment can succeed inside a call whose parent later
rolls back. The node must undo exactly the writes after the parent's
snapshot, including the inner call's logs. Snapshot identifiers can also
outlive the journal positions they referred to.

## What the kernel checks

[Snapshot isolation](RollbackTrace.lean) proves `Ghost.Rollback.snapshotIsolation`.
For **every finite trace** starting with a journal, a fresh revision counter
and no live snapshots, the projected node algorithm agrees with a reference
that saves full copies. The reference searches by identifier equality and
restores the saved value directly. The algorithm keeps only journal indices,
uses binary search, and undoes writes in reverse order.

- [Revision search](RevisionSearch.lean) proves that the search returns the
  right index for every live identifier. A rollback consumes that snapshot
  and every newer one, including snapshots at the same journal position.
  An absent identifier gives the invalid-revision outcome. Clearing the
  journal invalidates snapshots even when there are no entries.
- [Undo proofs](UndoProofs.lean) show that every index of the descending
  replay loop is in range and that each of the 14 journal entry kinds
  restores the previous observable value. The result covers repeated
  writes, account replacement, storage, balances, nonces, code, destruction,
  log order and indices, refunds, preimages, access-list membership and
  transient storage.
- The journal's dirty counts are part of the result. The separate increment
  for a RIPEMD touch survives rollback. The reference carries this increment
  into earlier copies, as proved by `explicitDirtySurvives`.

## Source correspondence and compiled checks

[The projector](project.py) checks the selected Go files against their
digests. [The extractor](project.go) parses the node and Go's
`sort.Search`, checks 16 direct journal append sites, and emits
[Snapshot.lean](Snapshot.lean). It translates revision expressions,
control flow, slices and setter patterns in a restricted syntax. An
unsupported pattern stops the check. The generated file must match byte
for byte. [JournalState.lean](JournalState.lean) specifies the observable
effects paired with those undo entries.

[The Go overlay](record_test.go) executes the compiled node in memory.
[The differential proofs](Differential.lean) compare the generated
[observations](Observed.lean) with [the projected values](Observables.lean)
by kernel reduction.

1. Fifteen rows exercise all 14 entry kinds, nested revisions, equal
   indices, consumed and missing identifiers, and both journal clear paths.
2. Six checkpoints cover real `ApplyCommit` and `ApplyDataCommit` calls
   with synthetic inputs, inner rollback, data retry, and outer rollback.
   Both hash and path trie backends must give identical observations.
   Lean checks the sender, totals, tree counts, log indices and lengths,
   revision counter and live identifiers.
3. Go also compares the state roots before and after each rollback and
   retry. It reapplies just the coin, flushes that root, opens fresh trie
   and StateDB instances over the same in-memory store, and checks the
   surviving balances, nonce, totals and leaf counts.

## Reproduction and limits

Run `scripts/check-protocol.sh` from the repository root with the
[verification toolchain](../README.md). The script accepts a local
ghost-node repository containing the pinned commit. The checks include
five source changes on temporary copies, seven rejected Lean statements,
and the expected theorem names and standard axiom dependencies.

The theorem concerns the observable journal effects in one StateDB
instance. It assumes successful reads, faithful translation and compilation,
well-formed object and access-list operations, stable value copies and
nonnegative revision identifiers without machine-counter overflow.
An invalid revision maps to `none` for the Go panic. Reverting a revision
does not rewind the next identifier. The model uses labels for byte values,
zero for an absent dirty count and an empty list for an absent log bucket.

The write-side projection, Go map and pointer semantics, storage caches,
the caller's choice of snapshot and error branches, hashes, and database
persistence remain outside the theorem. The root and reopen checks are
specific executions. They establish no general result about disk faults,
crash recovery, networking, or all EVM executions.
