# Which history can support a reveal?

Suppose a payout succeeds and the chain then selects a different branch
that transfers the same input. Two receipts may have been observed.
Only a receipt in the selected history counts toward the one-use bound.
A client needs the receipt's inclusion and the branch's finality to
treat that choice as settled.

Run `scripts/check-spend-once.sh --openings` as described in the
[opening proof](openings.md). All replay in this directory is for
verification. It adds no scans to a running node.

## From headers to one retained use

1. [The source check](project-branch.go) reads the pinned node's index,
   raw storage accessors, header selection and reveal root check. It
   requires the expected calls and guards, extracts the comparisons
   and counts read sites for [RootStep](RootStep.lean). The control
   flow projection is reviewed code. The checker does not translate
   arbitrary Go or verify a compiled binary.
2. [RootIndex](RootIndex.lean) considers one kind and 32-byte root at
   a time. The index records the earliest matching height. The proof
   handles roots repeated on either branch. `moveIsRebuild` shows why
   removing one suffix and adding the other gives the same entry as a
   fresh reconstruction. `eligible` includes the common ancestor and the
   incoming side path through the parent. `orphanExcluded` rules out
   roots found only on the discarded suffix. The negative control
   excludes the common ancestor on a scratch copy and requires Lean to
   reject the changed boundary.
3. [Branch](Branch.lean) applies these facts to a whole history for
   all queries. Each incoming attempt needs a verified statement
   and a successful root check. `retainedOrigin` finds a strictly
   earlier matching header on the selected history for every winner.
   The block containing the attempt cannot supply that header.
   `branchState` replays the prefix with the replacement events.
   `oneAfterReorg` and `noReleaseAfterReorg` apply the opening and
   purpose bounds after any finite sequence of allowed replacements.
4. [BranchCases](BranchCases.lean) uses the synthetic commit, full
   payout, transfer and actual change from the signed alternatives test.
   It begins at the shared commit and keeps only the pertinent coin
   roots and events. `observedReorg` checks the retained uses on both
   choices. `droppedRoot` checks that the old payout root disappears
   while the transfer's change root is available.

[Root-index publication](rootbatch/README.md) checks how individual key
edits become visible with the selected head. It covers abandoned batches,
invalidated partial entries, recovery and the decision to use a root on
either branch.

## Work on an indexed lookup

After the parent is available, the projected successful call to
`EligibleRoot` uses at most the following reads. Here `d` is the
number of parent links from that parent to a canonical header.

| Read | Canonical parent | Parent on a side branch |
| --- | ---: | ---: |
| Header | 1 | d + 1 |
| Canonical hash | 5 | d + 5 |
| Index head | 2 | 2 |
| First matching height | 1 | 1 |

`canonicalCost` has no dependence on the age of the root or chain
height. These counts say nothing about bytes per database operation,
disk latency, elapsed transaction time or building the index.
An unavailable or lagging index can cause the full node to walk the
parent path. That fallback can take work proportional to history.
An inconsistent header on the indexed hit path is an error.
The node tests in `core/ghosttree/root_lookup_test.go` on the node's
development branch check the calls on sparse histories, compare all
ordered pairs in a small fork tree to a walk, and exercise changed views.

## Premises

A checked starting history must have valid earlier references and an
accurate index when present. Blocks, heights, ancestry, chain selection
and the common prefix are supplied honestly. Incoming paths are in
order. All heights fit the node's unsigned representation. Index and
header reads are coherent for a successful lookup. Storage batches
commit together or are discarded. An unavailable index may use an
accurate parent walk. A change of the observed index or canonical head
during the check can require a retry.

The [opening assumptions](openings.md#trust-boundary) still apply.
In particular, replay must match the selected execution and unrelated
writes must preserve occupied marker slots. The proof does not establish
agreement between nodes, crash recovery, detection of every concurrent
database change or irreversible settlement.
