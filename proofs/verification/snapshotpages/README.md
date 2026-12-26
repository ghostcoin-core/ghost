# Restore snapshot pages

`snapshotEquivalent` relates the two snapshot builders for a stable, valid
tree. It compares packed notes, ordered witness bytes and the inputs to the
hint table constructor. The proof allows arbitrary sibling bytes and keeps
the same sibling readers on both sides. It applies to both witness formats.
`sameTables` lifts equality of the ordered inputs across trees to any
deterministic hint constructor.

`orderedSnapshot` connects the on-disk leaf reader to the same result.
It uses `readAllPages` to supply the packed notes and original witness
inputs from stable, accepted pages.

## Checked properties

- The new local reader asks for each page once, in order. Every page set has
  the required shape. A short final group of a larger tree uses individual
  local page reads. The previous last group could overlap by up to seven
  pages. Overwriting repeated entries from a stable history gives the same
  page array.
- The response length must match the requested size before the element checks.
  The first wrong page, kind, tree index or filled count stops the batch.
  The model distinguishes count and element failures for diagnostics. Go
  reports both as `ErrTreeHistory`.
- A page covers at most 4,096 positions, including a possibly short final
  page. All occupied positions occur once and fit the Go position width.
  The stored record widths are 420 and 436 bytes. The packed note is always
  429 bytes. Taking three bytes after its leaf gives the original note tag.
- Direct Pebble and LevelDB stores can scan eight or more consecutive
  records. Short runs and other stores keep their point lookups. The scan
  checks the whole prefix, four-byte position suffix and requested position
  before reading a value. An exhausted cursor, wrong key or nil value
  releases the iterator and retries that slot and the rest with point reads.
- `gapAfterPrefix` and `stopAfterPrefix` apply after any successful ordered
  prefix. Value or decode errors stop at the first failed slot. No point
  lookup occurs with an active cursor. A successful acquisition incurs
  exactly one physical release on all return paths. The action trace has
  at most 4,098 steps for any page, including one possible retry and one
  release. A point read counts as one step even when it uses both Has and Get.
- `rangeEquivalent` compares the resulting records and errors to point
  reads. `samePageObservation` preserves any subsequent deterministic
  observation, including the page root check or marker projection.
- Rechecking each tree at its anchor precedes hint construction. A history
  error, root mismatch or excess count stops the ordered build. Valid notes
  give the same tag sequence and positions as the separate history pass.
- Appending the precomputed 640-byte upper path gives the same bytes as
  appending those siblings separately in each record. The per-page record
  slices do not overlap. Coin witnesses are 1,024 bytes and witnesses that
  include a leaf are 1,056 bytes at release depth.

## Reading stored page roots

`pageRootsEquivalent` compares the roots used by the history view with
the original ordered point reads. Only complete pages are eligible.
Pebble and LevelDB scan tables with at least eight full roots in batches
of at most 4,096 roots. Smaller tables and other stores use point reads.
`rootCoverage` proves that concatenating the batches and final partial
page covers the original page range exactly. `denseRootCost` counts one
advance per stored root and one release per batch for complete reads.

A missing key, wrong key or value of the wrong width stops scanning.
The reader releases the iterator and resumes point reads at that same
page. The original decoder reports malformed widths. A missing root is
rebuilt from leaves before looking at the next page. A partial final page
always uses its leaves. `rootLeafRead` connects that rebuild to the leaf
model. `firstRootFailure` proves that a failed page discards the entire
result, including earlier copied roots.

## Reading a note bucket

`bucketPageEquivalent` compares the ordered and point readers after the
canonical view, geometry and tag index scan have succeeded. Both use the
same tag range and hit list. Sorting keeps duplicates. Filtering starts
at the requested position and excludes hits at or above the anchor count.
A positive limit clips the sorted sequence before any leaf read. Nonpositive
limits are unlimited. `clippedPrefix` preserves the 32-bit continuation
field even for repeated final positions.

A supported disk store can scan a run of at least eight selected positions
if it spans at most 16,384 keys and at most four keys per selection on
average. `selectedScanLimits` bounds all iterator advances, including skips.
`orderedBucketTrace` gives the exact trace for a complete, strictly increasing
run. A repeated position or failed skip releases the iterator before the
point lookup. Unselected bytes are never decoded. A requested record must
decode and pass its tag check before the next record. `bucketPageFailure`
keeps the first error and `acceptedBucketPage` keeps the order, tags and
continuation on success.

`anchoredBucketRead` proves that adding any interleaved hits beyond an
earlier count does not change its plan or logical leaf actions when the
observations below that count and the acquisition outcome are unchanged.
This does not bound allocations or internal work in the storage engine.

## Reproduction

With the node checkout in `NODE` and a scratch directory in `WORK`, run
these commands from this directory using the repository toolchains.

```sh
python3 project.py "$NODE" "$WORK"
python3 check.py "$WORK"
```

`project.py` verifies file digests. `project.go` checks typed Go statements
and selector bindings, extracts dimensions for `PageLayout.lean` and rejects
29 changed operators and 18 omitted statements in memory. The temporary
test overlay compiles a copy of the actual `readTree` body with a recording
history receiver. It observes 24 tree sizes and nine response scenarios.
A separate fixture runs the unchanged reader and database builders over
real in-memory history.
It compares every packed note, witness, bucket and overflow entry against
the history and the prior per-record path construction, covering 36,866
notes and 40,980 witnesses across all four kinds.

A second overlay records 18 compiled cursor cases in `PageReadRows.lean`.
It checks value consumption, error precedence, maximum position, nil versus
empty records and repeated release. Native tests compare ordered and point
reads on reopened Pebble and LevelDB stores through a history rollback and
exercise Pebble closure before acquisition and during an active scan.

`rootDifferential` compares nine compiled batch traces with the model,
including a late value error. The iterator overwrites its borrowed bytes
on each advance and release. Separate disk tests cross a 4,096-root
boundary and check a missing root before a malformed one.

The bucket overlay recompiles the selection, clipping and leaf loop plus
`nextBucketLeaf` with a recording store. The tag filter, record decoder
and sorting run as in the node. `bucketDifferential` compares all 18
compiled traces, status codes, returned indices and continuation fields
against the Lean reader. They include a wrapped store, skipped and requested
errors, duplicates, negative limits and the final 32-bit position.

The generated layout and finite observations must match the reviewed
Lean files byte for byte. `check.py` checks each named result and its axiom
dependencies, then requires the kernel to reject false claims and altered
scan thresholds and suffix widths.

## Scope

The Go mapping and fixture recorder are reviewed bridges to Lean. The
universal proof concerns their functional model. It assumes stable page
contents for the chosen canonical anchor, correctly reported root and
history observations, valid field widths, successful allocation and the
release configuration on a 64-bit host. Ordered and point reads must agree
on each non-fallback observation, including errors. Equivalence assumes
successful acquisition if selected. A refused acquisition is modeled
separately. The trace abstracts borrowed values as immutable bytes at the
time of consumption and records effective releases. The root comparison
applies to a fixed history with a stable choice of backend. It assumes
agreement only on accepted root bytes and reported I/O errors. A failed
root batch acquisition returns its own error before reading any record
in that batch. The comparison uses the same deterministic page hash
and observations of rebuilt leaves on both sides. It assumes the database
and standard library provide their advertised key and byte semantics,
including a sorted permutation for the position sort. The bucket proof
starts with a successful bounded tag scan. It assumes agreement only for
non-fallback reads of requested positions. The anchor comparison also
requires the same observed skips below the count.

The previous page schedule and witness loop are reference specifications.
Hashing, the Go compiler and runtime, database internals, PIR preprocessing,
concurrent mutation, lock scheduling, timing and process memory remain
outside these proofs.
