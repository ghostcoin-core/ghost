# Which confirmations survive a branch change?

A wallet may keep the header of a displaced block in memory. That alone
cannot confirm a payment. The block's **hash** must still occupy its
height on the selected branch.

The client test and Lean replay share [one table](branches.txt). A
heavier branch replaces four blocks with one. The old branch later
catches up in work and still loses the tie. One more block puts it ahead.
The original block then counts again. The test checks every held header
after each step, starting from heights 1,000, 5,256,000 and 4,294,967,629.

## Results for arbitrary linked branches

- A common hash fixes the path back to the same trusted start. The
  walk finds the last common block, keeps exactly that prefix, and puts
  the winning suffix in forward order. The removed and added counts
  equal the actual lengths. This also covers a shorter winner.
- The first branch to reach the highest work stays selected on a tie.
  The selected path is always a submitted route or the initial one.
  The [arithmetic result](../clock/README.md) gives the work increment
  for accepted headers on the two published schedules.
- A held block has a confirmation count precisely while it is on the
  selected branch. At one height two different blocks cannot both have
  counts. After replacement every displaced count disappears. Earlier
  counts are recomputed against the new tip.
- A confirmation count includes the block itself. Receipt depth counts
  only the blocks above it. In the checked tail the two-block settlement
  rule therefore needs at least three confirmations, a matching network,
  and a matching hash. A parent hash known without its header cannot
  supply that depth. This concerns the client settlement predicate.
  A single inclusion in a wallet interface has weaker meaning.

## How much history is read?

`unchangedSelection` proves that adding a constant to all heights and
another to all work totals leaves the modeled replacement and the read
count unchanged. A direct extension or a losing header does no backward
walk. A replacement takes one parent step per **new** suffix block and
one indexed comparison per step plus one at the common block. In the
fixture those comparison counts are 2 and 10 at every starting height.
An ordinary confirmation uses a held-header lookup and an indexed read.
For the client key-block lookup, `ownAncestor` checks the competing
branch's own ancestor and `keyInterval` bounds the backward distance
by 8,447 links. A seed below the pin requires the trusted key map.

These are operation counts. The Lean list models the contents of the
client vector. The proof does not assign a time cost to a Lean list
lookup. Deeper changes, allocating memory, maintaining the vector and
checking new headers can take longer. Initial synchronization is separate.

## Scope and checks

`scripts/check-ledger.sh` checks the implementation hashes, rebuilds
the replay and checks the proofs with Lean 4.24.0. It must reject three
deliberately false claims. Run the shared client case separately with
the same toolchain as the [header arithmetic check](../clock/README.md).

```sh
cargo test --release --locked --manifest-path client/Cargo.toml \
  --test header_chain retained_confirmations_across_both_replacements
```

The model assumes immutable records indexed by unambiguous block hashes,
a trusted starting point and representable indices. The selection rules
start at admission, after required header checks. The fixture uses
synthetic locally saved headers and the internal test parameters. It
exercises real difficulty, linking and confirmation calls without seal
checks. The binding between code and model consists of source checks and
shared test observations. It does not verify the Rust compiler, seals,
receipt authenticity, initial trust or the probability of a later fork.
The checked tail is represented as a linked path of full headers.
