# Receipt history projection

Run `python3 -B project.py NODE WORK/historyrecords` followed by
`python3 -B check.py WORK/historyrecords` from this directory. Use a fresh
output directory with the repository Go and Lean toolchains. There are no
sibling proof dependencies.

`project.py` checks the pinned Go files and both complete function bodies.
The typed projection extracts the nine accepted shapes, copy offsets and
lengths, marker order, refusal positions, growth guards and salt group size
from `core/ghostpriv/commit.go`. It rejects 26 changed syntax examples.
A test overlay calls the compiled `HistoryRecords` and `historyRecordRun`
on synthetic receipts. It checks the marker, leaf, padded note and salt
bytes before recording successful source positions, kinds and widths, or
the first wrapped error position and absence of partial output.

`check.py` compiles the modules and checks the exact theorem and axiom sets.
`receiptDifferential` compares 18 compiled cases and 78 sizing starts with
Lean. The checks also reject 12 false conclusions and six changed guards.
The following results quantify over arbitrary modeled inputs.

* `shape` proves accepted output kinds, count, order and field bounds.
  `sameSizing` aligns the nested receipt and log positions with the
  decoder's metadata stream. `fromOffset` covers a probe starting inside
  a receipt. Empty receipts and missing pointers stop sizing. Only the
  missing pointers fail decoding. Unrelated logs can also end a probe
  early, without interrupting decoding.
* `boundedScan` bounds the number of non-nil logs inspected per sizing
  probe by twice the estimate plus one. `oncePerRun` proves that a
  qualifying reservation covers the entire successfully decoded prefix
  it inspected without another sizing probe there.
* `apiOrder` gives the same ordered result as a direct pass, for any
  capacity growth that supplies the requested space. `orderedRefusal`
  proves that an earlier shape error wins over a later missing pointer.
  In either case the result carries the first error and no records.
  `noMissing` links ordinary entries to the reservation trace.
* `returnedSalts` proves that the modeled writes for a successful result
  preserve every source salt in order, assign distinct slots and leave
  the input unchanged. `chunkBounds` bounds the salt payload retained
  through one slot by 256 bytes, excluding allocator overhead.

The correspondence trusts the Go type checker, projector, compiler, test
overlay and the usual slice, allocation and copy semantics. Inputs stay
stable while reading. Counters and allocation sizes must fit Go integers,
and allocations must succeed. Account and topic comparisons are opaque
classifications. The source byte length matches its header. The capacity
model permits any sufficient allocation for a group of emitted records,
including a two-record reveal. The salt proof allows arbitrary observed
capacities and identifies fresh arrays by distinct abstract group numbers.
The bounds concern projected operations and payloads only. They provide no
wall-time, allocator, chain-wide throughput or cryptographic guarantee.
