# Copying pending state and preserving rollback history

`StateDB.Copy` must retain the current changes and the first recorded values
from the parent. These serve different readers. One describes the state
being committed. The other tells the history database how to undo it.
A new key needs a recorded nil value so that recovery removes it. A key
that was never touched has no history entry.

## Results

- [The copy program](CopyLayout.lean) is generated from the pinned Go
  sources by [project.go](project.go). [CopyMaps](CopyMaps.lean) proves
  byte, key and nested-map preservation, including nil versus empty slices.
  Each traversal can visit keys in any order. `copyExact` covers all four
  maps, and `finiteCopies` covers any number of copies.
- [Ordinary updates](CopyUpdates.lean) distinguish raw addresses from the
  address hashes used by the current-value maps. Slot labels already denote
  stored slot hashes. The first-write guard saves an account's block origin
  or the value present just before a slot write. Subsequent writes keep the
  original entry, including a present nil.
- [CopyHistory](CopyHistory.lean) proves that after any finite trace of
  these updates and copies, `latestWrite` identifies the current value and
  `originalEntry` identifies the parent value exactly for modified keys.
  `restoreAll` reconstructs every parent value from those two maps.
  `independentChildren` covers two different subsequent writes.
- [Compiled observations](record_test.go) start from a persisted parent,
  add a new account and slot, update and clear storage, commit a copied
  state and reopen a temporary disk database. The path backend recovers the
  parent using its history. The hash backend reads the earlier root. Both
  must produce identical rows. [CopyCases](CopyCases.lean) checks the
  results of [replaying](CopyProbe.lean) four histories with 28 map
  observations per backend, plus child and parent reads. The rows encode
  account nonces and slot values. The node tests also compare committed
  roots and exercise independent edits to copied byte buffers and maps.

## Scope

The model assumes a stable source during copying, exhaustive Go map
iteration, fresh independently writable maps and slices, ordinary Go
memory and assignment semantics, and initialized inner maps. It assumes
distinct address labels map to distinct current keys, consistent encoding
and storage keys, correct initial account origins and successful helpers.
The current-value projection includes successful ordinary updates only.
It omits storage no-ops that the node skips. Whole-account destruction,
consensus validity, concurrent changes, journal identity and crash
recovery are outside the theorem. The history theorem reconstructs logical
values. Database recovery is exercised by the compiled examples. The
translator, the observation mapping and implementation outside the
projected operations remain trusted.

## Reproduction

In this directory, with a clean output directory outside the sources, run

```sh
python3 -B project.py "$node" "$out"
python3 -B check.py "$out"
```

The first command compares source digests, regenerates the projection,
rejects 21 unsupported changes and translates eight controlled changes.
The second checks all 48 named results and their reported axioms. It also
requires rejection of 20 false claims. For every changed projection it
recompiles the affected modules and requires failure of the targeted
theorem and a previously passing concrete example.
