# Sorted index witnesses

The checked reader rebuilds the coin and data lookup indexes and marker
sets for restore. Its walk emits a sentinel and then leaves in increasing
key order. It can use compact rows when all occupied positions form a
prefix. Lookup positions with holes still use the sparse map builder.

## Equivalence

- [SortedPrefix](SortedPrefix.lean) proves the duplicate check and the
  dense selection criterion. For a duplicate-free walk of length `n`,
  positions below `n` fill precisely the first `n` slots. A sequential
  walk whose checked count agrees with its length selects this path.
- [SortedBase](SortedBase.lean), [SortedSparse](SortedSparse.lean) and
  [SortedLevels](SortedLevels.lean) compare zero-initialized rows with
  maps that distinguish absence from a zero digest. Any enumeration of
  occupied keys on each level gives the same parents. Every compact
  row has the expected width and every read includes the appropriate
  fallback for that level and position.
- [SortedOutput](SortedOutput.lean) proves `exactOutput` for any
  successful duplicate-free traversal. The selected reader gives the
  same mismatch values or the same root, keys and ordered bytes as the
  sparse reader. It preserves all 40 siblings and the five-byte position
  in each record. The position decodes to the input below `2^40`.
- [SortedWork](SortedWork.lean) bounds the compact rows by `2*n + 40`
  hash cells and proves the row arithmetic fits signed 64-bit indexes
  within the tree capacity. For 4,096 leaves including the sentinel,
  compact rows use 8,219 cells. The old level maps perform 180,305
  lookups during a successful build and read. The seen set, state
  reads, leaf and output buffers, headers and runtime are outside this
  count. Both implementations still produce all witness bytes.

## Correspondence and limits

[The projector](project.go) checks the ordered Go statements for the walk,
dense selector, both builders and shared output loop. It translates row
and sibling arithmetic, bounds, depth, root selection and field order.
The [compiled fixture](record_test.go) compares every byte against point
reads and exports positions, record sizes and occupied sibling masks.
[SortedCases](SortedCases.lean) checks 12 such rows including wide gaps.

The equivalence starts after the common traversal succeeds. It assumes
the same input leaves, stable state during the call, and deterministic
shared leaf digests, node combination, default values and encoding. The
model treats these values as arbitrary. The proof does not establish
cryptographic properties, arbitrary state validity, compiler correctness
or allocation success. The walk's failure branches and concrete field
layouts are guarded by source checks and selected compiled examples.

From this directory run `python3 -B project.py NODE OUT` followed by
`python3 -B check.py OUT` with a fresh output directory. The check also
requires unsupported edits to fail projection and translated edits to
break the relevant theorem and a concrete witness. It checks the
dependencies printed for every theorem against the shared allowlist.
