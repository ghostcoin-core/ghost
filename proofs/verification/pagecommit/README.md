# Commit a completed history page

The page branch of `History.applyBlock` constructs a page root from the
already stored leaves and the records staged in the current block. The
history lock covers that operation. The node can read a persisted prefix
in order on the supported disk stores. Every position starting at the
first pending slot still uses the ordinary pending-first lookup.

## Reproduce

Run `snapshotpages/project.py` and `snapshotpages/check.py` on the same
node first, keeping their checked files in `$work/snapshotpages`. From
this directory run the following with the repository's Go and Lean tools.

```sh
python3 -B project.py "$node" "$work/pagecommit"
python3 -B check.py "$work/pagecommit"
```

The projector checks the source digests and typed Go method bodies. It
translates the page bounds, kind guard, index arithmetic, scan threshold
and retry index. It also checks the pending lookup, read and release
paths and root-write order. Twenty-three edits to parsed copies must
fail the shape checks. A compiled test copy of the read loops substitutes
scripted storage, records the returned count and uses a short supplied
buffer. The 22 rows capture pending and persisted values, iterator and
point calls, errors, mixed widths, gaps and final uint32 positions. The
native tests exercise full pages, partial pages, rollback, replacements
and errors on both Pebble and LevelDB.

## Kernel results and limits

* `fullPositions`, `slotExact` and `pageLimit` link the closing position to
  the existing page model. A closing record is itself pending, so at most
  4,095 slots can be scanned. This includes a page ending at 4,294,967,295.
* `sameRead` and `firstFailurePreserved` compare the reads with the original
  pending-first loop. `fallbackTrace` resumes at the first gap. A database
  or decoding error stops the read. `releaseOrder` and `releaseExactlyOnce`
  account for the release before any point operation or return.
* `densePage` gives the exact read trace for a persisted prefix followed
  by pending records. `expectedRoot` gives the root-write arguments.
  `sameBlock` and `samePublication` preserve the staged result for any
  common deterministic writer and observer, including writer failures.
  `differential` checks all compiled observations.

These results assume the caller holds the history lock and supplies the
same validated records, pending slots and other batch operations. A
pending entry denotes a non-null record scoped to the selected kind and
tree index. The read-equivalence statements require successful iterator
acquisition when selected and matching non-gap iterator and point
observations on the candidate prefix. Acquisition failure is covered
separately. Iterator values are copied before reuse. Hashes, other record
validation, batch durability, backend behavior, scheduling, Go compilation
and the source-to-model correspondence remain outside the kernel proof.
The Go tests and syntax checks provide independent checks of that
correspondence.
