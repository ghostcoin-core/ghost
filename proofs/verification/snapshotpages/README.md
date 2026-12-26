# Restore snapshot pages

`snapshotEquivalent` relates the two snapshot builders for a stable, valid
tree. It compares packed notes, ordered witness bytes and the inputs to the
hint table constructor. The proof allows arbitrary sibling bytes and keeps
the same sibling readers on both sides. It applies to both witness formats.
`sameTables` lifts equality of the ordered inputs across trees to any
deterministic hint constructor.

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
- Rechecking each tree at its anchor precedes hint construction. A history
  error, root mismatch or excess count stops the ordered build. Valid notes
  give the same tag sequence and positions as the separate history pass.
- Appending the precomputed 640-byte upper path gives the same bytes as
  appending those siblings separately in each record. The per-page record
  slices do not overlap. Coin witnesses are 1,024 bytes and witnesses that
  include a leaf are 1,056 bytes at release depth.

## Reproduction

With the node checkout in `NODE` and a scratch directory in `WORK`, run
these commands from this directory using the repository toolchains.

```sh
python3 project.py "$NODE" "$WORK"
python3 check.py "$WORK"
```

`project.py` verifies file digests. `project.go` checks typed Go statements
and selector bindings, extracts dimensions for `PageLayout.lean` and rejects
four changed expressions in memory. The temporary test overlay compiles a
copy of the actual `readTree` body with a recording history receiver. It
observes 24 tree sizes and nine response scenarios. A separate fixture runs
the unchanged reader and database builders over real in-memory history.
It compares every packed note, witness, bucket and overflow entry against
the history and the prior per-record path construction, covering 36,866
notes and 40,980 witnesses across all four kinds.

The generated layout and finite observations must match the reviewed
Lean files byte for byte. `check.py` checks each named result and its axiom
dependencies, then requires the kernel to reject false control claims.

## Scope

The Go mapping and fixture recorder are reviewed bridges to Lean. The
universal proof concerns their functional model. It assumes stable page
contents for the chosen canonical anchor, correctly reported root and
history observations, valid field widths, successful allocation and the
release configuration on a 64-bit host. The previous page schedule and
witness loop are reference specifications. The checks concern the changed
record construction steps. Hashing, the Go compiler and runtime, database
internals, PIR preprocessing, concurrent mutation, timing and process
memory remain outside these proofs.
