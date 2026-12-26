# Reading a restore tail in order

Run from this directory after checking `snapshotpages` and `historyframe`
under the same fresh work directory.

```sh
python3 -B project.py "$node" "$work/tailread"
python3 -B check.py "$work/tailread"
```

`project.go` loads the typed `core/ghosttree` package. It matches the
complete bodies of `RestoreTail.Next`, `restoreRunLength`, `readRestoreRun`
and `checkRestoreEnd` and translates selected comparisons, widths and
arithmetic into `TailLayout.lean`. The projection checks include 39
mutated Go bodies. A compiled copy of the run reader substitutes the
iterator type and opener to observe acquisition, advances, fallback and
release. The other Go tests exercise the unmodified methods with real
Pebble and LevelDB files, wrapped stores and in-memory histories. Lean
replays 12 compiled prefix choices and 22 read traces. The checker also
requires the named results and rejects changed Lean statements and guards.

## Results

- `pageAligned`, `runPrefix`, `maximalRun`, `exactPosition` and `noEarlyBoundary` establish
  a nonempty prefix of consecutive positions in one page of one tree.
  A run cannot read past a page check, a rollover or the last 32-bit slot.
- `storedEntry` and `sameFields` relate the checked record layout and
  eight-byte height to the returned leaf and tag. `fallback`, `scanFailure`,
  `firstFailure` and `onePhysicalRelease` describe retry and stopping order.
  `boundedRun` counts at most 4,098 abstract leaf operations per run. A point
  operation includes its optional lookup, and acquisition is separate.
  `denseActions` proves that successful gap-free scans issue one advance
  per entry and a single release.
- `replaySeries` and `sameGroup` justify computing the frontier after the
  read. Internal steps cannot fail a position, rollover or page check.
  `collapsedMarkers` proves the one-step count for each marker run.
- `sameBlock` covers arbitrary interleavings and positions. It preserves
  the first error or the entire per-kind working state, including order,
  indices, frontier and tags. `wrappedBlock` needs no iterator agreement.
- `atomicFailure` leaves the original cursor and empty output on failure.
  `directChild` and `samePublication` include the canonical child and applied block gates,
  final position and root checks. `fromFrame` links a correctly encoded
  block entry to the original single-slot transition through `writtenCoverage`.

## Assumptions

This is a source-linked refinement of the checked loops. The Go-to-Lean
mapping, compiler, standard library, native value layout, allocation and
lock behavior are trusted. The caller supplies an initialized tail,
page-aligned capacity, a stable history under the read lock, and values
within the Go field widths. The original and grouped reads observe the
same header, history, point responses, page roots and final checks.
`Stable` requires acquisition success on eligible scans and agreement
between non-gap iterator responses and the corresponding point responses.
Acquisition failures and independent scan errors have separate stopping
and cleanup results. The proofs do not require an iterator to return an
existing point value after a gap.

Header and frontier computations are deterministic parameters. The proofs
cover their call order at validation boundaries and the data passed to
them. They assume the supplied observations and do not establish database
durability, process scheduling, hash properties, snapshot authenticity
or correctness of the entire chain.
