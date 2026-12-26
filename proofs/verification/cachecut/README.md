# Shortening lookup cache updates

The Rust lookup and spent-marker trees cache only internal nodes. In an
append or rewind the predecessor and the right edge can change. The former
loop resized and cleared both locations at all 40 levels. The new loop
stops when a row has the same width and both slots were already empty.

## Why that is sufficient

A populated parent needs all its in-bounds children. If one of those
children is empty, its parent must be empty, and so on up to the root.
Equal width means the old and new right edges have already reached the
same parent position. Every higher width is therefore unchanged. Both
conditions matter, including when both operations take the same slot.

[CacheInvariant](CacheInvariant.lean) proves how full invalidation
preserves this property for an append, shortening and unchanged widths.
It handles the separate one-step initial allocation for the borrowed data
marker list. [CacheStop](CacheStop.lean) proves that the skipped rows
would be unchanged by a full traversal. This gives equality of all row
lengths and all optional cached values, without any assumption about the
hash function.

[CacheRead](CacheRead.lean) covers individual publications, including
partial trees created by sibling requests. A reader can populate two
children at different times. A parent can be published only once both
in-bounds children are present. Reading with a shared borrow can populate
slots but cannot erase them.

Copying also uses a shared borrow. The implementation copies parent rows
first, then reverses the collected rows to restore their storage order.
The proof permits a different read time for every slot. A parent observed
as present implies that its children remain present at their later copy
times. [CacheReplay](CacheReplay.lean) shows why child-first copying
would be insufficient for the early stop. A child copied before publication
could be empty in the copy while the parent copied later is populated.

[CacheHistory](CacheHistory.lean) derives the invariant by induction over
these operations. `exactUpdate` proves equality for every reachable state,
and `sameRead` transports equality through any deterministic later read.
The Rust caller supplies a legal predecessor and last position, as in the
pinned lookup, coin marker and data marker insert and rewind paths.

## Work

[CacheWork](CacheWork.lean) counts one visit per execution of the update
loop body. No update exceeds the old row count. During a cold build of
`n` entries after the sentinel, with no intervening cache reads, the
exact total is `n + floor(n/2) + ... + floor(n/2^39)`. It is at most
`2n` for every predecessor order. Two cold builds of 8,192 entries require
32,766 visits, down from 655,360. Reading a root between every insertion
can still require a complete sweep. These counts exclude the map,
hashing, allocation and copying costs.

## Reproduce

Run from this directory with the project toolchains and a fresh work path.

```sh
work=$(mktemp -d)
python3 -B project.py "$work/cache"
python3 -B check.py "$work/cache"
cargo test --locked --release --manifest-path ../../../client/Cargo.toml --lib lookup::
cargo test --locked --release --manifest-path ../../../client/Cargo.toml --test lookup_index
```

[project.py](project.py) pins the owning Rust files and extracts the
production cache. [extract.rs](extract.rs) uses the locked Rust parser
to lower the two index shifts, ordered row operations and stop predicate.
It checks the construction, both recursive child reads, sibling queries
and clone order against supported syntax. The Lean interpretation uses
a normalized loop over the same ordered levels.

[driver.rs](driver.rs) adds a visit counter to a scratch copy and uses
opaque node labels. The kernel checks 14 before/after traces, including
every row's occupancy, visit count and comparison with a full sweep.
Three altered guards must change both translation and compiled results
and then fail kernel checks. A reversed clone order must fail projection.
The [Rust tests](../../../client/src/lookup/cache_tests.rs) use the real
node operation and compare actual slots, roots and siblings with full
invalidation and an independent rebuild, including a paused reader.

The source translation, Rust compiler, standard vector and `OnceLock`
semantics, borrow exclusivity, and normal completion of allocations are
trusted. The timeline assumes shared reads do not remove initialized
values. There is no compiler refinement, timing or cryptographic claim.
