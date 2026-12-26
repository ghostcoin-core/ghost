# Copied state to retained path history

`RoundTrip.lean` and `RoundWords.lean` compose the checked `statefinal`,
`statecopy` and `pathrecovery` rules. The scope is one existing, surviving
account in a block with at least one successful ordinary transaction.
Each transaction has a surviving journal dirty, such as a nonce change,
and reaches an intermediate root. Other accounts keep their previous
values. A copy can occur at any of these boundaries.

## Result

- `changedExact` derives the keys that emit writes from `nodeTx` and
  `nodeUpdate`. Returning to the preceding value during a transaction
  skips the slot. `phaseOrder` shows that permuting emitted keys produces
  identical maps.
- `deepExact` covers the three live object caches. The input writes cover
  even those keys warmed only by no-op writes. `traversed` derives coverage
  for copying all four current and original maps. `copiedTrace` connects
  that copy to the first-write history.
- `originals` derives the complete reverse delta from the committed
  original maps, including nil entries, overwrites and unchanged slots.
  `admissible` proves canonical order, distinct keys, field widths and
  aggregate limits from input bounds. A stored word takes at most 33 bytes.
- `retainedBlock` follows the five serialized tables through recovery,
  preserving the parent's state ID and removing the child's mapping.
  `roundTrip` covers both committed reads and the encoded state before
  rollback. `numericTrip` proves the recovered numeric value for every
  key. `pairTrip` specializes to a live object copy between two arbitrary
  batches and discharges the trace premise.

`record_test.go` uses a temporary file-backed path database. Two batches
with eleven writes cover repeated changes, creation, removal and a return
to the starting value. The test copies after the first batch, commits the
copy, closes the store, reads all five history tables, reopens the child,
recovers its parent and reopens again. `RoundChecks.lean` compares the
captured current and original maps, raw tables, roots, state IDs and reads.
`RoundInstance.lean` applies the general theorem to the finite sample,
checking every premise for its model.

## Boundary

The caller supplies the live account's slim encodings, valid parent trie
decoding, distinct bounded roots, retained parent ID, block number, and
successful store and trie operations. The slot keys are positive 32-byte
history labels, with a 20-byte owner and a parent slim encoding shorter
than 256 bytes. The sufficient index bound is 37 times the number of
input writes below 2^32. The numeric result assumes 32-byte input words.
The single address uses the same label in separate raw and hashed spaces.
The observed trie operations use a finite association of exact fixture
images with their measured roots.

The projection checks selected Go syntax and derives the cache fields
and commit arguments. Adjacent stages check their own source projections.
The proofs concern these models. They assume faithful translation of
labels, accurate copied tries, and successful persistence. There is no
claim about account destruction, concurrent mutation, crashes, corruption,
general trie root computation or the correctness of the Go compiler.

## Reproduce

Use the pinned Lean toolchain and a clean shared build directory. First
run the `project.py NODE WORK` and `check.py WORK` stages for `statefinal`,
`statecopy` and `pathrecovery`, each in its matching subdirectory. This
stage reuses their verified source and object files from the same build.

```sh
python3 -B proofs/verification/recoveryroundtrip/project.py "$NODE" "$BUILD/recoveryroundtrip"
python3 -B proofs/verification/recoveryroundtrip/check.py "$BUILD/recoveryroundtrip"
```

The projection uses the union of the prerequisite Go source pins. It runs
altered-source checks on private copies. Lean rejects the two missing
origin maps, a swapped cache source and false outcome claims. The
production node is untouched.
