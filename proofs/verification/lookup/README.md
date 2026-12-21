# Can a lookup leave out a matching coin?

The same lookup tag can occur on several leaves. Given an authenticated
index produced by the specified insertions, a completed lookup includes
**all matching global positions exactly once, in increasing order**.

The [key ordering](LookupKey.lean) uses the 16 tag bytes, five position
bytes and the node's eleven trailing zero bytes. Each [insertion](LookupHistory.lean)
links the new position at index one above the global position. The proof
reuses the ordered index model with an auxiliary mathematical occupancy
map. The implementation needs no additional storage.

[The lower neighbor](LookupLow.lean) gives the true first position or
proves absence. [Each membership witness](LookupMember.lean) then names
the next entry or establishes that no later match remains. A missing
response does not establish absence. [A complete traversal](LookupRead.lean)
cannot jump over another copy, repeat a position or stop early.

## How much history is needed?

[For one tag](LookupBound.lean), given the root and access to the witnesses,
the raw witness cost is 1,332 bytes times one plus the number of matching
positions. The initial witness is needed even when the tag is absent. A
traversal exists for every legal tag. Arbitrarily many successful insertions
of *other* tags leave the result and that byte count unchanged, even if the
actual witness bytes change.

This is not a bound for an entire wallet recovery. The witness needs a
trusted header and a valid path for the correct tree. The proof assumes
that a successful path check authenticates the indexed fields. It says
nothing about ownership of a note, transport overhead, private retrieval
cost or the availability of data. The browser's older-coin scan is unchanged.

## Reproduce

* `scripts/check-ledger.sh` records the real coin and data roots at 13
  prefixes each, with low and membership witnesses for 13 tag queries.
  The node verifies the first positions, absences and membership results.
* `scripts/check-spend-once.sh --openings` checks all 12 coin insertions
  and 91 recorded entries. [The example](LookupExamples.lean) includes
  four copies of one tag, an absent tag and the largest tag.
* Run `cargo test --locked --release --manifest-path client/Cargo.toml --test lookup_index`.
  The wallet independently constructs the same roots and witnesses and
  compares the SHA-256 digest of each ordered transcript. The digest
  covers the root followed by every low witness and its matching
  membership witnesses. The test also verifies each result directly.
