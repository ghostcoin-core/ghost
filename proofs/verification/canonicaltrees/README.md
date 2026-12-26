# Native coin trees across a branch change

`CanonicalTrees::follow` can rewind to a common ancestor, attempt a new
suffix, and fail after some writes. What can the caller still read?
For a journal reached from genesis, a refused update restores the prior
logical state. On success the retained hashes through the ancestor come
from the prior branch. Every later retained hash comes from the supplied
checked headers, including a checkpoint moved beyond the old tip.

## Proofs

- [TreeFrontier](TreeFrontier.lean) instantiates the shared frontier
  invariant for the native right edge, completed root and rollover.
  The global position advances once per append. The folded root agrees
  with the padded tree for arbitrary supplied node and empty labels.
  [TreePrefix](TreePrefix.lean) checks cursor preservation on rejection,
  equality with replay on a forward read, and the latest matching count
  in a recent-first search. The two matches are independent. Equal
  roots at different counts are allowed.
- [TreeFork](TreeFork.lean) finds the highest linked common height in
  range. Replacement requires two representable 128-bit sums and
  strictly more work than the displaced suffix. Equal work or overflow
  keeps that suffix. Contiguous input is required for attachment.
- [TreeWrite](TreeWrite.lean) and [TreeJournal](TreeJournal.lean) cover
  the list, position, marker and three root checks, prefix growth even on
  partial failure, and reversal from the first changed block's snapshot.
  They reuse the linked-index inverse from coin recovery. An accepted
  journal replays exactly after a failed replacement.
- [TreeFollow](TreeFollow.lean), [TreeRetention](TreeRetention.lean) and
  [TreeRoute](TreeRoute.lean) compose those steps. Every incoming block,
  even one below the new checkpoint, must match its header hash, list
  digest and all three rebuilt roots after applying exactly its prefix.
  The two journal drains retain the correct bounded suffix, with
  snapshots only for changed blocks. Successful attachment publishes
  the proof's tip when its last hash observation agrees with that tip.
  Refusal preserves the state. All decisions preserve the journal invariant.
- [TreeReuse](TreeReuse.lean) checks local reuse of the immediately
  preceding verified coin root. A call begins with an empty cache after
  any rewind. Each successful block establishes the premise for the next.
  A coin append forces a fresh read. A marker-only block may reuse the
  prior coin root and still compares every root. With coin roots obtained
  by frontier replay, both runners agree on the first error, partial
  writes, journal, rollback, published state and report. A successful
  nonempty batch evaluates the coin root once plus once for every later
  block that appends coins.
- [TreeKeep](TreeKeep.lean) requires the snapshot and checks the complete
  ordered later lists against their headers before consulting a witness.
  Membership records the snapshot position and optional append.
  Absence leads to the first later spend or to unspent when all lists
  omit the marker. Reading a cached status requires the same marker,
  network, height and hash.

## Correspondence and limits

[project.py](project.py) stages sections of `client/src/restore.rs`,
`lookup.rs` and `header_sample.rs`, the tree constants, and shared Lean
definitions and proofs. [extract.rs](extract.rs) translates 18 constants
and expressions from Rust syntax. It checks repeated uses and pins the
remaining syntax independently. The enclosing control flow, arithmetic
model, library operations and mapping from native states to logical
rows are reviewed by hand. This is a functional model with checked
examples. It does not establish compiler correctness or a complete
translation of the Rust program.

[driver.rs](driver.rs) compiles the native frontier, journal, index,
marker set, witnesses, checked-tail accessors and keep-up routines with
synthetic public headers. It uses deterministic labels for digest calls
and supplies already decoded root fields. It checks retained hashes,
witnesses and roots against replay from genesis, retries corrected
updates, and exercises old and recent prefix matches and a compressed
last-position fixture. It counts coin-node calls during 64-block
extensions with different append frequencies. The kernel compares 42
follow and 22 keep-up outcomes with [TreeFixtures](TreeFixtures.lean),
including retained journal summaries, selected marker positions and
stale reads. The driver does not build header proofs or contact a node.

Proofs assume coherent checked-tail observations, deterministic digest and
witness results, valid predecessor and cache behavior, and representable
native sizes, positions and height arithmetic. The compiled cases run on
a 64-bit host. The model checks work-sum overflow explicitly. Header
authentication, primitive security, memory exhaustion, process failure
and the implementation of native collections are outside these claims.

## Replay

Use the repository Lean version, Rust 2024 and the pinned dependencies
of `codeproofs` in the local Cargo cache. From this directory run

```sh
work=$(mktemp -d)
python3 -B project.py "$work/trees"
python3 -B check.py "$work/trees"
```

The checker expects 99 local theorems and 16 generated comparisons,
rechecks 23 shared results, and restricts axiom reports to the existing
kernel allowlist. Sixteen source changes must change both the translated
rule and compiled output. Another 23 edits must change the residual
syntax. Lean must reject the altered rules and 24 false semantic claims.
