# Publishing a canonical block

[HeadBridge](HeadBridge.lean) expands the direct canonical head call in
[publication](../publication/README.md) and uses the retained number, header
and body from [storage](../storage/README.md). The main result,
`Ghost.HeadPublication.publishedReadback`, identifies the stored header and
block with the newly published candidate under the read assumptions below.
A normal return precedes removal from the future queue and notifications.
A critical exit has no caller suffix. Fork selection and chain switches are
outside this package.

## What the writer changes

[HeadSchedule](HeadSchedule.lean) checks the order of
`BlockChain.writeHeadBlock`, including the calls inside
`HeaderChain.SetCurrentHeader`.

1. Stage the header and fast-sync hashes, the canonical hash at this
   height, every transaction location in order and the full block hash.
   A failed marker put stops at the failed entry.
2. Stage the root-index move in the same batch. If it reports an error,
   delete its head to disable the index. Failure to stage the deletion
   stops the writer.
3. Submit the batch. A write error goes to the critical exit. An
   acknowledgement allows the writer to call history synchronization.
4. Even if history synchronization returns an error, update the current
   header, cached header hash, snap head and full block head in that
   order. The safe and finalized pointers stay unchanged. Gauge actions
   record the source height supplied to each conversion.

The database can expose the new markers while the in-memory pointers
still identify the previous head. The cache proofs concern the writer's
program order. They give no simultaneous snapshot guarantee for readers.

## Reading the result

[HeadBytes](HeadBytes.lean) checks big-endian conversion, minimal unsigned
transaction heights and distinct physical addresses. [HeadPhysical](HeadPhysical.lean)
proves that marker reads on a byte-addressed store agree with the logical
batch, including arbitrary intervening root-height edits. The
[root-index proofs](../rootbatch/README.md) address the meaning of those
edits on a branch.

[HeadMarkers](HeadMarkers.lean) and [HeadRead](HeadRead.lean) check the
database accessors and the transaction-cache decisions.

- A nonempty ancient canonical hash takes precedence. An empty value
  falls back to the key/value store. A skipped ancient callback leaves
  the zero hash.
- A zero marker or missing number prevents head lookup. A full block also
  requires a decoded header and body.
- A positive block height round-trips through the current transaction
  index format. Height zero encodes as an empty slice and reads as absent.
  A hash repeated in a body resolves to its first position. The legacy
  branches use a hash lookup or a supplied decoded entry.
- A cache hit wins over a database lookup. A successful cold read fills
  the cache. A missing transaction yields a progress error only when
  indexing is known to be incomplete.

## Checks

In the repository root, use the project's Lean and Go toolchains and set
`NODE` to the selected node source directory. Run the packages in this
order in a fresh output directory.

```sh
work=$(mktemp -d)
for pkg in publication storage headpublication; do
  python3 -B "proofs/verification/$pkg/project.py" "$NODE" "$work/$pkg" || exit 1
  python3 -B "proofs/verification/$pkg/check.py" "$work/$pkg" || exit 1
done
```

[The projector](project.py) pins the input files. [The translator](project.go)
reads the Go syntax, extracts key bytes, marker sources and ordering,
cache ordering and read guards, and checks the surrounding statements.
Of 38 changes to temporary Go copies, 32 must fail structural checks.
The other six must change the projection and break both a theorem and a
concrete witness. [The checker](check.py) also rejects 27 false claims
and checks the theorem names and axiom dependencies.

[The overlay](record_test.go) runs the original writer against synthetic
blocks in memory. [HeadCases](HeadCases.lean) compares 16 runs at three
observation points, including repeated hashes, height boundaries, a partial
index update and history sync failures. The recorder compares physical
keys and values before normalizing labels. Separate tests check nine
critical exits in disposable child processes, legacy reads, cache priority,
missing records and three successive public calls with direct parents.
No block is mined and no transaction is executed.

## Assumptions

The restricted translator, compiled Go runtime and freshly checked sibling
modules are trusted. The proof assumes the chain mutex, consistent block
identities, immutable valid headers, unsigned 64-bit heights and 32-byte
hashes. Hashes are labels. The interpretation of body and header data
assumes successful serialization and decoding and consistent lookup results.

Both acknowledged batches must expose the relevant writes in order.
For the head batch the physical edits must follow the projected marker
order. Root-height edits may occur between markers. An empty value
represents absence for the modeled reads. Root planning, history results,
transaction indexing progress and underlying cache operations are inputs.
The model omits metrics conversion details, cache replacement policy,
backend atomicity, durability, crash recovery and consensus finality.
A critical exit makes no assertion about which data persisted.
