# Replacing a canonical branch

The head writer can publish several blocks before it publishes the
candidate. This matters for transaction indexes. A transaction in a
displaced block can return in an earlier replacement block, in the
candidate, or nowhere. These give three different index histories.

## From parent reads to publication

- [The walk](ReorgWalk.lean) first steps back on the taller side, then
  steps back on both sides to the first matching hash. A missing current
  block, old parent and new parent are distinct outcomes. The old read
  takes precedence if both parents are missing.
- [The common ancestor](ReorgAnchor.lean) follows from keyed parent
  observations with heights decreasing by one. Both distances, the ordered
  height interval and the last intermediate height follow from the walk.
- [Fork publication](ReorgBridge.lean) joins the walk to stored work,
  selection and import. On the ordinary nonextending path with totals
  available, canonical publication requires an accepted import with head
  selection enabled, successful storage, a winning candidate and a
  successful walk. The log and side-event results cover call order.
- [Index cleanup](ReorgIndexes.lean) preserves the order and repetitions
  of deleted transaction hashes except those already on the intermediate
  branch. An occurrence in the final candidate alone does not spare the
  index from deletion. [Readback](ReorgEffects.lean) shows how the final
  write restores it.
- [Canonical readback](ReorgCanonical.lean) builds the cleanup inputs
  from the store after the intermediate writes. Under a bounded run of
  nonzero reads ending in a zero, exactly that run of heights is cleared
  before the final write. Entries beyond the first gap remain untouched.
  The archive takes precedence over live data. A failed archive callback
  yields the zero sentinel. Whole-suffix results require a nonempty
  incoming branch. The separate raw update equations also cover rewinds.
- [Cache readback](ReorgCache.lean) connects the purge to the first
  transaction lookup, including the pending-index response for an absent
  hit. A successful read fills the cache at the new location. Failure
  during the parent walk leaves prior entries alone.

## Scope and checks

The Go projection checks the parent reads, decision order, cache purge,
intermediate writes, hash difference, key deletion and batch order. It
extracts the height, hash and zero comparisons. The proof assumes
faithful finite reads, stable block and transaction identifiers,
successful writes, and the stated content and archive observations.
The bounded cleanup result excludes unsigned wrap. The raw pruning
equation includes it. Cache results describe sequential reads with no
intervening refill or eviction. No conclusion here establishes crash
recovery, atomic visibility across the writes, or network finality.

The compiled fixture uses in-memory chains and inert transaction labels.
It compares 16 cases before and after the final head write, including
missing ancestors, both kinds of returning transaction, a gap followed
by an unrelated marker, and a prefilled transaction cache. It does not
execute transactions or validate seals. The checker also rejects false
Lean results and changed Go statements independently of source digests.

Run from the repository root with the pinned node repository available
locally. This builds the dependencies in the same temporary directory.

```sh
scripts/check-protocol.sh --imports /path/to/ghost-node
```
