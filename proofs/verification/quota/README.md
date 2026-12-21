# How much history must a node check before it agrees to rebuild?

A node can reject an oversized restore snapshot after at most 132 position
probes across the four histories. This bound depends on the fixed tree
depth. It is the same at genesis and after years of blocks. One probe can
involve both a presence check and a record fetch. Other fixed lookups for
the canonical header and history head are separate.

## What the kernel checks

- [BoundedRead](BoundedRead.lean), [SnapshotCount](SnapshotCount.lean) and
  [ProbeLimit](ProbeLimit.lean) model the exact midpoint, lower and upper
  updates in `History.countAt`. A search starts with 2^32 possible slots.
  Each step leaves at most half the interval width. No position repeats. After 33
  steps further fuel cannot change the result, even on inconsistent data.
  Every visited read error stops the search. On error-free data whose
  visible records form a prefix the result is exactly its length.
- [QuotaPolicy](QuotaPolicy.lean) proves the four-count decision and all
  intermediate word bounds. A zero setting leaves restore off. Activation
  also requires the module and a budget from 65 through 1,048,576 MiB.
  With the 64 MiB reservation and 96 KiB per record the maximum is
  11,184,128 records. This is smaller than one full tree. Once one kind
  rolls over, the full first tree alone requires rejection. This relies on
  the history filling earlier trees before writing a later one.
- [RestoreGate](RestoreGate.lean) covers publication after a rebuild, clearing
  a failed update, waiting for another anchor identifier after unavailable
  state, one exclusive section for queries and updates, and at most eight
  workers per pool. Reaching the current 20-block anchor from the head
  takes at most 19 parent steps given connected consecutive headers.
- [Persistence](Persistence.lean) checks which states the hash database
  attempts to persist on clean shutdown. With an attached history or all
  four lookup fields, the extra loop visits the anchor through the head
  exactly once each, at most 20 heights. The index and block number fit
  in unsigned 64-bit words even at the last possible height. The modeled
  import covers the anchor and every later lookup state if commits succeed
  and the same headers are canonical on restart. This does not repair a
  missing state, guarantee a disk write, or enable the restore service.
- [HistoryReplay](HistoryReplay.lean) checks the separate startup walk
  from a known fork or genesis. With verified parent links, eight levels
  of at most 256 endpoint hashes cover every unsigned 64-bit range in
  order, exactly once. Only blocks without records can share a write.
  Each write contains at most 256 entries. Given atomic writes with the
  corresponding head, any interruption leaves a prefix whose remaining
  suffix starts at the next height on the same branch. This bound applies
  to traversal storage. A full rebuild still visits every relevant block
  and can read a header more than once.
- [QuotaWindow](QuotaWindow.lean) checks the shared request count and
  validated client map for arbitrary interleavings of locked transitions.
  Reservations alone leave both unchanged. A validated request from an
  older window must pass the new checks when the generation differs.
  The per-client usage and generation comparison are inputs here.

## Connection to the implementation

Run `bash scripts/check-ledger.sh /path/to/node-checkout` from the repository
root. [The projection](project.py) checks the selected node sources by digest
and uses a temporary Go test overlay. It regenerates [the limits](BudgetRows.lean)
and [the observed counts](CountRows.lean). [BudgetExamples](BudgetExamples.lean)
computes both search paths and checks the returned counts, position counts
and record fetch counts against those observations. The real loop runs
against virtual storage for four kinds, eleven boundaries, six heights and
missing or later records where representable. No large database is needed.
Go tests also cover read failures, budget edges, concurrent admission and
a restart. The offline path in `cmd/geth/chaincmd.go` uses `MakeChain`
without attaching a tree history. On the selected node the tests close
such a chain at heights 40, 59 and 178. They reopen it, check the state
roots and serve the snapshot and ordered tail with canonical lookup
digests. The history tests check the selected node's write boundaries,
resume after read or write failure, unwind, a change of branch across
several groups, a missing incoming header and the maximum block number.
[The checker](check.py) requires each theorem, checks the reported axioms
and rejects eleven deliberately false claims.

The source mapping is reviewed manually. These are proofs about the modeled
operations, with comparisons to running Go code. They assume the database,
mutex, time and generation semantics stated above. They give no bound on
process memory, request latency, syncing a node, locating older snapshots,
constructing an admitted snapshot, or reading a wallet's history. No
property of query privacy, user identity, scheduling fairness or network
availability follows from them.
