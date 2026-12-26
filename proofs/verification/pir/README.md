# Private Information Retrieval (PIR) protocol verification

This verification package checks the core PIR server/client protocol, snapshot
retention and restart lifecycle, wire decoding and work bounds, bulk fallback
range limits, and query-shape index independence against the pinned node
implementation in `core/ghostpir/`.

It complements [restore](../restore/README.md) (which verifies 128-bit Shoup
multiplication, NTT stage addressing, modulus switching, and the primality
certificate for `Q`) and [quota](../quota/README.md) (which verifies bounded
history probing, snapshot admission budgets, and request window accounting).

## What the kernel checks

- [PirLayout](PirLayout.lean) is extracted directly from the pinned node Go AST
  by [project.go](project.go), pinning ring dimension `N = 2048`, modulus
  `Q = 2^50 - 16383`, grid bounds `MaxRows = MaxCols = 16384`, 40-byte wire
  headers (`GPQ1` / `GPA1`), `SnapshotInterval = 20`, single-slot atomic
  retention (`Snapshotter.cur`, `BulkServer.cur`), bulk tree top level
  `TopLevel = 20`, page-set width `PageSetPages = 8`, hint/index table record
  sizes, and request decode-before-work call ordering.
- [SnapshotRing](SnapshotRing.lean) models `snapshot.go`, `ring.go`, and the
  `BulkServer` lifecycle in `bulk.go`:
  - `SnapshotNumber` anchor rounding to multiples of `SnapshotInterval = 20`
    and `ring.go` modular coefficient range preservation (`addMod`, `subMod`,
    `signedMod < Q`).
  - Generalized bounded snapshot retention ring (`RingState`) for arbitrary
    capacity `cap` (instantiated to the node's single-slot capacity `1`):
    capacity invariance, unique retained IDs and anchor heights across
    arbitrary build/serve/evict/reorg/restart traces, deterministic lookup by
    ID or height, clean misses for evicted or uncommitted builds, rejection of
    unready builds, and restart preservation of committed snapshots while
    discarding staged incomplete builds.
  - `BulkServer` restart recovery: pruned anchor states clear `cur`, enter
    interval wait without serving stale data, and recover cleanly on the next
    anchor.
- [ServeBounds](ServeBounds.lean) models `database.go`, `wire.go`, `server.go`,
  `bulk.go`, `databases.go`, `tables.go`, `index.go`, and `budget.go`:
  - Valid grid placement: every in-range record index locates within
    `col < cols` and `row + cellsPerRecord <= rows` without straddling columns,
    and out-of-range indices are rejected cleanly.
  - Strict wire decoding gate: `decodeQueryGate` bounds wire byte length
    (`<= 209,715,240` bytes), magic, snapshot seed, column count (`<= 16384`),
    and per-coefficient range (`< Q`) before any matrix work runs. Refused or
    cancelled requests perform zero multiply-accumulate operations and spend
    zero shared window budget.
  - Per-request work (`rows * cols * N <= 2^39` multiply-accumulate steps) and
    answer size (`<= 234,881,064` bytes) are strictly bounded by pinned grid
    limits independently of chain height, and budgeted windows bound batch work
    by `totalCap * maxMacOps`.
  - Bulk fallback bounds: `Blocks(after)` returns strictly ascending blocks in
    `(max(anchor, after), head]` (at most `19` blocks), `TreeTops` carries at
    most `4096` top nodes at release depth `32`, `PageSet` windows stay within
    `[0, totalPages)` with fixed width `min(8, totalPages)`, hint table
    buckets keep at most `16` inline slots with in-bounds overflow ranges, and
    index bucket bit widths lie in `[1, 24]`.
- [QueryPrivacy](QueryPrivacy.lean) models `client.go`, `wire.go`, `server.go`,
  and `bulk.go`:
  - For any valid grid shape and any two target record indices `i, j < records`
    (including distinct columns and rows) with any valid client randomness,
    wire-encoded PIR query packets are accepted with identical byte length,
    identical 40-byte header/envelope structure, identical client work counts,
    identical server decode/MAC/inverse-NTT/modulus-switch execution step
    counts, identical answer wire header and byte length, and identical server
    log metadata.
  - Bulk fallback endpoints (`Header`, `Tops`, `Blocks`) return public
    chain-derived responses independent of wallet key, and `PageSet` bulk
    fetches use fixed-shape page windows independent of target page.
- [PirCases](PirCases.lean) verifies every live observation exported into
  [PirRows](PirRows.lean) by [record_test.go](record_test.go) against the Lean
  models and theorems.

## Reproduction

With Lean 4.24.0, Go 1.26+, Python 3, and a read-only checkout of the pinned
node repository at commit `12987ead9fff1d33ac56b766238a285ffcee455d`:

```bash
work=$(mktemp -d)
python3 -B proofs/verification/pir/project.py /path/to/ghost-node "$work"
python3 -B proofs/verification/pir/check.py "$work"
```

`project.py` verifies exact SHA-256 digests for all 19 pinned node Go files,
runs `project.go` to check `PirLayout.lean` byte-for-byte, and executes
`go test -mod=readonly -count=1 -overlay ... ./core/ghostpir` covering both
existing node PIR tests and `TestPIRProtocolObservations` to check
`PirRows.lean` byte-for-byte. `check.py` verifies all 56 theorems under
`-DwarningAsError=true`, checks that only standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) appear, scans for zero `sorry`/`admit`/custom
`axiom`/`native_decide`, and runs 15 negative controls that the kernel must
reject.

## Scope and assumptions

- **Manual source correspondence:** SHA-256 pinning and Go AST extraction detect
  source drift, and the live Go overlay tests real execution against the
  modeled invariants, but the correspondence between full Go control flow and
  the Lean state machines is reviewed manually.
- **Cryptographic hardness assumption:** `QueryPrivacy.lean` proves structural,
  wire-length, header/metadata, log, and execution-step non-interference.
  Computational indistinguishability of the RLWE ciphertext coefficients
  `b_j = a_j * s + e_j + Delta * [j == col]` from uniform elements of `R_q`
  depends on the Ring-LWE hardness assumption for `(N = 2048, Q = 2^50 - 16383,
  ternary s, eta = 21)` and the AES-256-CTR PRNG, which are outside this Lean
  proof.
- **Operational boundaries:** These proofs do not bound Go garbage collection,
  wall-clock latency, side-channel timing of CPU instructions, OS scheduler
  behavior, or network-layer traffic correlation.
- **Retention ring specialization:** In the pinned node, `core/ghostpir/ring.go`
  implements the polynomial ring `R_q`, while `Snapshotter` (`snapshot.go`) and
  `BulkServer` (`bulk.go`) retain a capacity-1 active snapshot slot.
  `SnapshotRing.lean` proves the general bounded retention-ring invariants for
  any capacity `cap` and specializes them to `snapshotterSlots = 1` alongside
  the `BulkServer` restart/wait state machine and `ring.go` coefficient bounds.
