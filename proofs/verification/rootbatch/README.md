# Publishing the first-height index

A root that appears only on a discarded branch cannot justify a reveal
on the retained branch. This extends the [branch proof](../branches.md)
to the row updates behind the index head. It concerns earlier roots of
both the coin and data trees. The first height zero means genesis.
A missing key has a different representation.

## Staging, interruption and recovery

[PhysicalKeys.lean](PhysicalKeys.lean) models lists of writes and
deletions. The last edit for each key wins. Distinct keys commute,
including identical root bytes in different trees.
[BatchPlan.lean](BatchPlan.lean) checks the individual decisions against
the [node comparison](../RootStep.lean). Moving a correct index to a new
branch gives the same first heights as starting again from genesis.
[FiniteEdits.lean](FiniteEdits.lean) constructs finite lists realizing
the plan and the clear and rebuild passes.

[Publication.lean](Publication.lean) uses the following outcomes.

- Discarding the batch keeps the old selected chain and all its rows.
- Publishing a complete incremental or rebuilt index with the new head
  gives the first heights on that chain.
- If staging fails, the caller can publish a new branch with the index
  marked unavailable. Even an arbitrary list of partial writes cannot
  make those entries visible through the index in this state. Updating
  incrementally from that state is excluded. A finite store can be
  cleared and rebuilt.

[CommitHistory.lean](CommitHistory.lean) proves the consequences after
any finite sequence of such operations from a checked history. It
derives root eligibility on the selected ancestry, earlier inclusion
for a retained use, single use with the marker preservation premise,
and exclusion of release after retained revocation. Rebuilding at the
same tip leaves the retained events unchanged.

## Comparison with the selected node

Run these two checks from the repository root.

```sh
bash scripts/check-ledger.sh
bash scripts/check-spend-once.sh --openings
```

[The recorder](record_test.go) uses the node's memory database, real
root-index update and lookup code, and a test header provider. It
considers all 225 ordered pairs of 15 possible tips, including moves
to the same tip, shorter branches and repeated roots. Both kinds use
the same five possible root byte strings. The checks compare the first
heights before and after each move and the ten eligibility decisions
on the candidate parent before the move. The packed representation
preserves these fixed-length vectors by [BatchPacking.lean](BatchPacking.lean).
[BatchExamples.lean](BatchExamples.lean) checks the recorded decisions
against a separate calculation from the paths.

The recorder also discards staged batches and returns a simulated I/O
error at each possible write count, 883 interruptions in total. On
error it follows the caller's rule of deleting the index head in the
same batch. Both kinds then report an unavailable index for every
root tested. Rebuilding reproduces the uninterrupted result. The Go
map iteration order can vary. The counts cover the possible stopping
positions for the observed runs, without enumerating every ordering.
The [source check](../project-branch.go) checks the caller's staging
and invalidation logic separately.

## What remains assumed

Batch visibility is atomic. A published ready head names the selected
tip in a coherent view. The implementation uses the stated plan and
key encoding, storage honors each write and the supplied header ancestry
and fork point are correct. On the comparison path the recorder stages
a head pointer with the index and supplies canonical ancestry from the
test provider. It does not run a network, prove database durability
under power loss or exercise every concurrent reader interleaving.
The earlier branch and opening assumptions still apply. Successful
indexed lookup has the [same read bounds](../branches.md#work-on-an-indexed-lookup).
Recovery and a walk while the index is unavailable can read history.
These proofs run outside transaction processing.

## Header comparison

[RootWalk](RootWalk.lean) proves that saving the canonical value at the
first matching header gives exactly the same height, side-branch flag and
digest as computing the hash again. The successful walk now hashes one
header per side block plus the fork itself. [WalkDecision](WalkDecision.lean)
relates the result to the earlier eligibility theorem. It still requires
the second index read and both final canonical observations for acceptance.
An unavailable index keeps its separate fallback decision.

[WalkParents](WalkParents.lean) proves that testing reference identity
before comparing hashes keeps the same meeting point, edit sequence and
fallible fold of edits. A shared reference saves two hash computations.
Separate copies still require both hashes. Both proofs assume that a
reference has a stable header value and that hashing is deterministic.

[WalkFixtures](WalkFixtures.lean) checks 40 compiled observations with
stable and changed canonical and index reads, both earlier and side roots,
absent keys and failed reads. These are finite comparisons.
