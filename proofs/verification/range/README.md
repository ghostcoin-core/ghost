# What a header range proves

A wallet checking a position in a supplied range can use a short path.
For every leaf count that fits in 64 bits, a valid path carries at most
63 sibling nodes inside its peak and 63 other peaks. Each node takes
48 bytes. The **6,048-byte** bound covers these two lists only. It
excludes the count, leaf, header, proof of work and transport framing.

## Questions the kernel checks

- **Which header occupies an index?** The set bits of the count partition
  the indices into disjoint perfect trees. The index fixes the peak and
  every left or right step. The client places the peak among the others
  before folding them from the right. A missing leaf, incorrect list
  length, different final digest or work overflow fails verification.
  See `verification` and `exactShape`.
- **What work belongs to it?** An accepted path reads the work before the
  leaf and the total. Relative to a matching reference forest with the
  stated binding assumptions, the interval starts at exactly the sum of
  the earlier leaves. Each unit of work below the total has a position
  and cannot belong to two different indices. Zero-work leaves occupy
  empty intervals. See `inclusion`, `verifiedPoint` and `onePoint`.
- **Can the same position have two different answers?** Under the
  explicit binding assumption below, `headerAtIndex` gives equality
  of header hash, work, path and both returned sums. For whole sequences,
  `sequenceBinding` gives the same ordered header hashes and work.
  `logExistence` supplies a finite record for a successful full build.
  It includes every tagged leaf, tree pair, peak pair and count frame.
- **How much old history does the calculation need?** The full build
  visits every leaf. `allCalls` counts exactly twice as many hash inputs
  as leaves for a nonempty range. `fullMatchesPeaks` checks the result
  against the fixed decomposition. `restart` proves a saved stack can
  continue with just the new leaves. It holds at most 64 peaks. One more
  leaf merges at most 63 pairs when the new count fits. This is a property
  of the algorithm. It makes no claim that a wallet persists that stack.

The arithmetic uses natural numbers with explicit 128-bit work checks.
The hash is an abstract function. `Binds` assumes that equal outputs on
the compared inputs imply equal encoded messages. The checks use the
client's length-prefixed tags, fixed-width big-endian counts and node
fields. The client uses the **same** pair tag within trees and when
bagging peaks. The root count determines the shape. These results assume
the relevant binding property and do not prove it for a hash function.

## Relationship to running code

[The projection](project.py) reads the Rust tags, node width and the
[shared table](positions.txt). It checks exact digests of the client
sources. The Lean functions model the selected Rust calculations by hand.
A change to the sources requires checking that correspondence again.

The fixture has 13 leaves with weights 1 through 13. Each row lists the
index, weight, preceding work and total, then the sibling and other peak
weights. The client uses the actual hash and verifies each path. The
kernel executes the same arithmetic with a constant hash for these
examples only. The Rust tests also cover every index of sizes 1 through
65 and a maximal-length path at the largest count. The kernel must
reject four false results about order, bounds and overflow.

```sh
scripts/check-ledger.sh
cargo test --release --locked --manifest-path client/Cargo.toml --test header_sample -- range_work_matches_the_shared_table header_positions_cover_each_unit_of_work_once largest_header_path_and_checked_work mountain_range_paths_give_each_leafs_work
```

A range root supplied by a caller cannot establish that the indexed
headers are ancestors of the selected tip. The current node does not
commit this field in its headers. The sampled client credits only its
checked, linked tail. This proof neither changes the network nor
establishes sampling confidence, finality or payment latency.
