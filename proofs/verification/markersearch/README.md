# Reusing marker searches in history sync

Run from this directory with Lean 4.24.0 after checking [history](../history)
under the same fresh work directory.

```sh
python3 -B project.py "$node" "$work/markersearch"
python3 -B check.py "$work/markersearch"
```

A call to `History.Sync` holds the history lock. Each `applyRange` starts
with a fresh array. The first marker of each kind in a nonempty block
searches for a slot. Later markers of that kind advance its cursor. Only
a successful batch write carries the staged array into the next block.
A rollback, retry or separate `ApplyBlock` call starts a new search.

## Results

- [The path proof](MarkerPath.lean) uses the previous successful answer
  to identify exactly which new midpoints were also old midpoints. The
  answer can be either endpoint of the remaining interval. No assumption
  of a packed list is needed.
- [The read proof](MarkerRead.lean) preserves the original logical
  midpoint sequence, count and stopping point. `probeOrder` gives the
  physical reads in order after removing previous observations and
  positions written by the committed block. [A new failure](MarkerFault.lean)
  is the last physical read. A cold hint, a different index or the final
  uint64 index uses all original point reads. The last index can wrap
  back to position zero on that same index.
- [The index proof](MarkerIndex.lean) covers the ascending search,
  including first free slot, read failure and exhaustion. [Placements](MarkerWrites.lean)
  describe the committed interval and all subsequent rollovers.
  [The two marker kinds](MarkerKinds.lean) use independent hints. Every
  position fits in 32 bits even when the exclusive end is 2³².
- [Replay](MarkerCommit.lean) relates a successful per-kind projection
  to point search in either direction. It preserves the ordered slots
  and final marker presence and height data. `interrupted` uses the
  successful batch prefix from `Ghost.History.failedWrite`. Starting a
  fresh search on that prefix gives the same next slot or error, and a
  successfully replayable suffix gives the same final data.
- [The cost proof](MarkerCost.lean) bounds the total physical point
  lookups inside a series of successful `markerCount` calls starting
  cold on one kind and index. For first and last answers `a` and `b`,
  `productionBound` gives both `b + 33` and `b - a + 66`. The proof
  charges new lookups to the count increase and the change in the number
  of absent pivots. It allows gaps. `appendSeries` extends the bound
  through the next successful count after a committed block. A move to
  another index starts a new series. The bounds exclude full earlier
  indexes visited by `nextFree`, separate record checks, writes, and
  the cost of the database operations themselves.

## Correspondence and limits

[The projector](project.go) loads the typed Go packages. It checks the
complete normalized bodies of `markerCount`, `countAt`, `nextFree` and
`commitHead`, plus the marker assignment branch and the nonempty commit
sequence. It checks selected surrounding operations in order, the field
widths and the record tags. It translates the midpoint, reuse guards,
stage update, kind test and cursor arithmetic into [MarkerLayout](MarkerLayout.lean).
Other control flow is modeled by hand. The source pins and 21 modified Go
snippets check for drift.

[The compiled overlay](record_test.go) records 16 point and reuse traces,
including gaps, failures, cold reads and boundary positions. [Lean checks](MarkerChecks.lean)
every recorded count and probe list. The Go tests compare cumulative
lookups against both bounds, exhaust the eight-slot occupancy shapes and
check raw history bytes after interruption, retry and reorganization.
The checker verifies 57 named results and separately recompiles 12
[quota](../quota) results. It requires rejection of 13 false statements
and five changes to generated guards or arithmetic.

The model assumes successful atomic batch publication, distinct slot
keys, correctly decoded uint64 heights, and a stable view under the same
history lock. Previously successful probes remain valid except for
committed writes. Newly reached addresses can return any result,
including an I/O or decoding error. An intermittent new fault on a
skipped address is outside this model. A failure carries its address,
with the Go tests checking actual errors. Replay assumes identical input
records, validation of the committed prefix and unchanged unrelated
operations. It abstracts other record bytes, callback and storage
internals, concurrency outside the lock and Go compilation.
