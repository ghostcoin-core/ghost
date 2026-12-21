# Bounds on new issuance

The [integer schedule](../../../docs/spec/06-consensus-and-emission.md)
pays zero at genesis. Each later block pays at least the tail reward
and at most the first reward. A later block cannot pay more than an
earlier positive-height block, including at a half-life change or after
the shift count saturates. Lean checks this for all heights in both
published profiles.

| Target spacing | First reward in wei | Tail in wei | First block at the tail |
| --- | ---: | ---: | ---: |
| 30 seconds | 6,923,560,000,000,000,000 | 200,000,000,000,000,000 | 10,750,502 |
| 60 seconds | 13,847,120,000,000,000,000 | 400,000,000,000,000,000 | 5,375,252 |

At every height fitting a 64-bit header, total issuance from this
schedule fits in 128 bits. The tail continues. The result does not
assert a fixed supply cap.

## Why the rounding matters

Multiplying by a larger input while the previous term shrinks could, in
principle, change the order. The proof uses two facts simultaneously.
The next inner term cannot increase, and it cannot drop by more than
half the input difference plus one rounding unit. Distinct offsets in
the same period are separated by at least four input units. The lower
bound on each inner term then gives the order of the products. All
divisions in the proof are integer divisions. The last offset of each
profile is checked exactly to handle the boundary between periods.

[MachineReward](MachineReward.lean) checks the descending 24-step
loop, including modular products, subtractions and wide right shifts,
against those integer formulas. [Order](Order.lean) proves monotonicity.
[Supply](Supply.lean) bounds the cumulative amount.
[Samples](Samples.lean) checks both sides of the first tail height and
uses monotonicity to prove the cutoff for every positive height.

## Reproduce the comparison

Run `bash scripts/check-ledger.sh`, optionally with a local node
repository containing the pinned revision. The source projection locks
the two parameter sets, the reward program and the block credit. The
test overlay runs the actual reward code and compares 48 values with
Lean, including genesis, the tail, boundaries of the fixed-point shifts
and the largest height. The two deliberate negative controls require
the kernel to reject a genesis subsidy and a premature floor.

The check assumes the documented semantics of Go integers and the
unsigned arithmetic library. It covers the scheduled subsidy on a
single retained chain with one credit per valid block. Correct fork
selection, account storage, fees, initial allocations and whether the
deployed network actually applies that rule require separate evidence.
