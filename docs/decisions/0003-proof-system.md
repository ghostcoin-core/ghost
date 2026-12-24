# Decision 0003: the proof system and the hash inside proofs

Status: settled from the browser benchmark results, 2026-10-17.

## Decision

Ghost's proofs are made with Plonky3, pinned to revision `0d803737b681`
(`0d803737b681774186cd283b1fd2d8e493655c82`, the one revision every
`Cargo.toml` in the repository names; amended 2026-11-03, see "Revision").
The benchmark records of this decision were made at the earlier revision
`f98331687e47` (`f98331687e47106a64ab82a77e2e1d0d66c9161b`), which every
result record names. The proof library and the hash are one decision:

| Item | Settled |
|---|---|
| Library | Plonky3, revision `0d803737b681`, a hash-based STARK with no trusted setup |
| Field | BabyBear, with a degree-8 extension field for challenges (247 bits); historical benchmark records below used degree-5 (154 bits) |
| Polynomial commitment | FRI, in its hiding form, with a hiding Merkle commitment |
| Hash inside proofs and in the trees | Keccak-256 |
| Security level | The rule of [spec 09, section 4.1](../spec/09-quantum-safe-accounts.md): at least 128 proven classical bits (64 proven quantum bits) under `p3-security`'s `ProvenSecurity` estimator (Johnson list-decoding / round-by-round regime) with grinding counted at half, plus at least 128 conjectured bits under the standing random-words bound (ePrint 2025/2010 §1.5). The historical 43-query "128 conjectured" / "129 from queries alone" figures rested on the up-to-capacity Reed-Solomon proximity-gap conjecture, which was disproved in November 2025 (Crites & Stewart, ePrint 2025/2046; related results by Diamond & Gruen, ePrint 2025/2010); the gate in `proofs/src/stark.rs` now refuses that 43-query configuration. Proven security of at least 128 bits classical and NIST Category 1 quantum, grinding counted at half, over the whole bundled proof remains a hard requirement before mainnet (see "Proven security" and "Standing conjecture and proven standalone gate") |
| Zero-knowledge mode | On, in the configuration that ships, with 154-bit salts |
| Blowup | 2^4 (rate 1/16), 62 queries, 16 grinding bits on the queries and 16 before the batching challenge (updated from historical 2^3 / 43 queries) |

The standalone configuration that ships in `proofs/src/stark.rs` is
`keccak-256/hiding-fri/blowup-2^4/queries-62/grinding-q16-b16-o0/ext-8/zk`,
which meets the proven 128-bit classical / 64-bit quantum floor with grinding
counted at half. Earlier benchmark records on this page were measured at the
historical configurations
`keccak-256/hiding-fri/blowup-2^2/queries-57/grinding-q16-b0-o0/ext-5/zk` and
`keccak-256/hiding-fri/blowup-2^3/queries-43/grinding-q16-b16-o0/ext-5/zk`,
which targeted 128 conjectured bits under the up-to-capacity proximity-gap
formula (disproved in November 2025, ePrint 2025/2046) before the project
moved the standalone gate to proven security.

This settles the outline's starting picks of Plonky3 and "a fast proof-friendly
hash". The library is kept; the hash is not a proof-friendly one.

## Order of the tests

A candidate had to pass soundness, zero-knowledge and the security level first.
Speed in the browser decided only among candidates that passed.

1. **Soundness.** Every one of the 418 completed proofs verified, in the
   browser and in the native build, and no run failed.
2. **Zero-knowledge.** Every counted record has zero-knowledge mode on, built
   through the hiding commitment scheme and the hiding Merkle commitment. The
   Keccak-256 trace height at blowup 2^2 is 1,024, above the library's
   zero-knowledge minimum of 134 for the openings and queries in use. A
   configuration that cannot be built in zero-knowledge mode was refused, not
   measured: Keccak-256 at blowup 2^1, because its constraint degree is 3.
3. **Security level.** Every historical benchmark record below reached 128
   conjectured bits under the library estimator at the time (72 proven bits at
   blowup 2^2 with 57 queries; 80 proven classical / 40 proven quantum bits at
   blowup 2^3 with 43 queries). That historical "128 conjectured" target rested
   on the up-to-capacity Reed-Solomon proximity-gap conjecture
   (`log2(1/rate) * queries`), which was disproved in November 2025 (Crites &
   Stewart, ePrint 2025/2046; related results by Diamond & Gruen, ePrint
   2025/2010). Since 2026-10-24 proven security is a hard requirement before
   mainnet: at least 128 bits classical and NIST Category 1 quantum, grinding
   counted at half, proven for the whole bundled proof. The shipped standalone
   prover in `proofs/src/stark.rs` now gates on and achieves >= 128 proven
   classical / >= 64 proven quantum bits at blowup 2^4, 62 queries, degree-8
   extension (see "Standing conjecture and proven standalone gate").
4. **Native verification.** The chain verifies every proof natively, never
   inside an elliptic-curve proof. The native build verified the chosen proof
   in a median of 8.51 ms (largest 9.23 ms) at blowup 2^2. The coin reveal at
   the configuration that ships verifies in a median of 8.08 ms on the build
   machine ([measurements](../benchmarks/reveal-parameters.md)).
5. **Speed.** Only then the 10-second target.

## Hash choice

The outline picks the most-studied hash that meets the speed target, and the
benchmark plan fixed the rule before measuring: Keccak-256 is the more studied
of the two candidates, so if it meets the target on both the Mac Studio and the
emulated mid-range phone, not a real device, it is chosen over Poseidon2. It
meets it on both, so the hash is Keccak-256, inside the proofs and in the
trees.

**Passed over: Poseidon2** (over BabyBear, width 24). It also met the target,
and it is faster and smaller: at blowup 2^2 a warm median of 1.61 s on the
emulated phone against 2.77 s, a proof of about 343 KiB against about 998 KiB,
and about 13 MiB of WebAssembly memory against about 158 MiB. It was passed
over because it is the less studied hash, and the rule puts how well studied a
hash is ahead of speed once the target is met.

What the choice costs: Keccak-256 proofs are about three times as large and
take longer to verify in the browser than Poseidon2 proofs would, and they cost
the chain block space (see "Cost on the chain").

## Measured against the 10-second target

**The 10-second target is met** on the Mac Studio and on the emulated mid-range
phone, not a real device. A configuration meets it when both the median warm
proving time and the slowest cold proving time are 10 seconds or less on both,
and no run failed.

Every figure is from the single-thread WebAssembly build with SIMD, in Chrome,
with zero-knowledge mode on. The emulated phone is the same Chrome on the same
Mac Studio with the renderer process, worker included, throttled 4x by pausing
and resuming it. It is not a real device.

| Hash | Blowup | Device | Cold median / slowest | Warm median / slowest | Proof size median | Verify median (browser) | Meets target |
|---|---|---|---|---|---|---|---|
| Keccak-256 (chosen) | 2^2 | Mac Studio | 0.76 s / 0.77 s | 0.69 s / 0.72 s | 997.8 KiB | 0.01 s | yes |
| Keccak-256 (chosen) | 2^2 | Emulated mid-range phone, not a real device | 2.99 s / 3.17 s | 2.77 s / 3.09 s | 997.5 KiB | 0.01 s | yes |
| Keccak-256 | 2^3 | Mac Studio | 1.16 s / 1.20 s | 1.04 s / 1.10 s | 729.8 KiB | 0.01 s | yes |
| Keccak-256 | 2^3 | Emulated mid-range phone, not a real device | 4.91 s / 5.20 s | 4.47 s / 4.93 s | 730.4 KiB | 0.01 s | yes |

The slowest proof of the whole run was about 5.2 seconds (Keccak-256, blowup
2^3, emulated phone, a cold run). At the chosen blowup the slowest was 3.17
seconds, about a third of the target. The threaded build was not run; it is the
build a user normally gets, and the single-thread build is the slower fallback,
so the result holds for it too.

The target is not relaxed. If a later measurement misses it (see "What would
reverse this decision"), nothing switches automatically: Keccak-256 is the
provisional baseline, not locked, and there is no automatic Poseidon2
fallback. Switching the hash is a founder decision, informed by the evidence
of the scale work (amended 2026-10-24, see "Proven security"); if no hash in
Plonky3 meets the target, the proof system is revisited as the outline
requires.

## Blowup

Blowup 2^2 is the lowest that Keccak-256 can run at in zero-knowledge mode.
Blowup 2^3 also meets the target and was measured beside it:

- Proof size: 749,519 bytes instead of 1,023,438 (median, native), 26.8 percent
  smaller.
- Browser proving: about 1.6 times as long on the emulated phone (4.47 s
  against 2.77 s warm median), still under the target.
- Browser memory: 260.0 MiB instead of 157.6 MiB of WebAssembly memory.
- Native verification: 7.56 ms instead of 8.51 ms (median).

The proof is padded to one fixed length, so every private transaction uses the
same blowup.

**Amended 2026-10-20: blowup 2^3 with 43 queries.** Rate 1/4 with 57 queries
gives only 114 conjectured bits from the queries, and 120 with its grinding
counted at half, so it does not meet the rule of spec 09, section 4.1. Two
configurations reach 128 from the queries alone: rate 1/4 with 64 queries and
rate 1/8 with 43. Rate 1/4 with 64 queries makes the longest proof wider than
the proof field of spec 07 (about 1.4 MB by the same bound), which would change
the transaction format; rate 1/8 with 43 queries bounds it at 1,053,331 bytes,
inside the 1,310,720-byte field. So the blowup is 2^3. The cost is proving
time: 1.62 times as long natively for the coin reveal (median 1.35 s against
0.84 s), and proofs are about 19 percent smaller (median 957,516 bytes against
1,187,533). Whether the 10-second proving target still holds on the target
devices at this cost is measured separately; this amendment does not depend on
it, and a miss is reported against the target, not answered by lowering the
security level.

## Proven security

**Amended 2026-10-24: proven security is a hard requirement before mainnet.**
The whole bundled proof (the leaf proofs, every layer of the recursion and
the losses of composing them) must be proven to at least 128 bits classical
and to NIST Category 1 against a quantum attacker, with grinding counted at
half. Until it is, the chain does not launch on mainnet. This replaces the
earlier rule that the proven figures were a goal and not a gate. Today's
proven figures, 80 bits classical and 40 quantum at the configuration that
ships, do not meet it; neither did the earlier 72 at blowup 2^2 with 57
queries. The conjectured figures (128 classical, 64 quantum) are unchanged
and are still stated, but they are not proven figures and do not count
toward this requirement. A weaker proven bound is not a known attack; it
means the argument is not finished.

The argument, the parameters it would need and every step not yet
established are in [the scale security argument](../scale/security.md). The
configuration that ships and every measured number on this page are
unchanged by this amendment.

The same amendment settles the hash: Keccak-256 is the provisional baseline,
not locked, and there is no automatic fallback to Poseidon2. Switching the
hash is a founder decision informed by the evidence of the scale work.

## Standing conjecture and proven standalone gate

**Amended 2026-12-24: relabeling conjectured figures after ePrint 2025/2046.**

- **What was disproved.** The up-to-capacity Reed-Solomon proximity-gap
  conjecture (used in the legacy ethSTARK query formula `log2(1/rate) * queries`,
  which produced "129 conjectured bits from 43 queries at rate 1/8" and "128
  conjectured bits" in earlier sections of this document) was disproved in
  November 2025 by Elizabeth Crites and Alistair Stewart, "On Reed-Solomon
  Proximity Gaps Conjectures" (ePrint 2025/2046), alongside distance-distribution
  results by Benjamin E. Diamond and Angus Gruen (ePrint 2025/2010). The
  correlated-agreement up-to-capacity conjecture, WHIR's mutual correlated
  agreement up to capacity, and DEEP-FRI's list-decodability-to-capacity
  conjecture are all false. No Ghost document treats those historical
  up-to-capacity conjectured figures as standing security claims.
- **What the pinned estimator computes.** At Plonky3 revision `0d803737b681`,
  `p3-security`'s `ConjecturedSecurity` already replaced the disproved
  up-to-capacity formula with the standing **random-words bound** (ePrint
  2025/2010 §1.5): `b = num_queries * (-log2(rho + eta)) + query_pow` with
  `eta = (log2(e/rho) * rho) / log2(|F|)` (about 2.95 bits per query at rate
  1/8 over a 154-bit field, and about 3.97 bits per query at rate 1/16 over a
  247-bit field), plus a commit-phase folding round error term. The old
  ethSTARK formula is isolated in `legacy_conjectured_error` and is not called
  by Ghost. `ProvenSecurity` computes round-by-round soundness in the proven
  Johnson list-decoding regime (ePrint 2024/1553 Theorems 2 & 3 with the DKT26
  Johnson line-MCA commit bound, ePrint 2026/2056 Theorem 5.12).
- **What the code gate enforces.** `proofs/src/stark.rs` gates every standalone
  statement on `proven_bits_half_grinding >= 128` (128 proven classical / 64
  proven quantum bits with grinding counted at half) in addition to
  `conjectured_bits_half_grinding >= 128`. The shipped standalone configuration
  (`ext-8`, blowup 2^4, 62 queries, 16-bit query and batch grinding) passes
  this proven gate; the earlier 43-query rate 1/8 configuration is refused by
  `check` and covered by unit tests in `proofs/src/stark.rs`.
- **Threshold halving (ePrint 2026/858).** Chai and Fan, "FRI Soundness Above
  the Johnson Bound via Threshold Halving" (ePrint 2026/858), proves a bound
  above the Johnson radius of `(1 - delta/2)^q`, which at rate 1/8 yields under
  1 bit per query (`-log2(1 - 0.875/2) ≈ 0.83` bits/query), weaker than the
  1.4556 bits per query already proven in the Johnson regime for Ghost's stage
  2 recursive design, so it does not reduce Ghost's 96-query bundle parameter.

## Revision

**Amended 2026-11-03: every Plonky3 crate moves to `0d803737b681`.** The
recursion layers of the scale design check child proofs in their own
constraints, which needs a lookup or permutation argument; `p3-uni-stark`
has none. The new revision is upstream main of 2026-10-26. Its `p3-lookup`
(LogUp) and `p3-batch-stark` crates provide the argument, and
`proofs/src/lookup_check.rs` proves and verifies a lookup with them in the
configuration that ships. Why this revision, and not the separate
Plonky3-recursion crates, is in the
[stage 2 design](../scale/stage2-design.md), "Proof library for the layers".

Ghost's own code did not change with it. The configuration, the security
gate and every statement are the same, every existing test of `proofs/`, `client/`
and `benchmarks/` passes unchanged, and the web app builds. Proofs made at
either revision verify at the other: a data reveal proven at each verified at
the other on 2026-11-03, so a node pinned to the earlier revision still
accepts the web app's proofs. No recorded proof fixture exists, so none was
regenerated. The benchmark records and the measured numbers on this page keep
the revision they were measured at.

At this revision `p3-batch-stark` publishes each AIR's LogUp terminal unmasked,
even under the hiding PCS, and the share of a lookup across several AIRs is a
partial sum over that AIR's trace. Checked on 2026-11-04: every statement
proven with the batch STARK (the batch, root and shrink layers and the ML-DSA
chunks) has a public witness, so none relies on hiding its terminals, and the
reveal and every statement with a secret witness are uni-STARK proofs with no
lookups. A statement with a secret witness may use lookups across AIRs only
after every crate moves to a revision with the masking on main. The table
is in the stage 2 design, "Proof library for the layers", and
`benchmarks/scale/layer_witness.py` holds the repository to it.

## Cost on the chain

From the native run (a Linux virtual machine on the same Mac Studio, threads
on, a high-end machine and not a typical node):

- A private transaction carries a proof padded to 1,028,144 bytes plus 164
  bytes of public inputs at blowup 2^2, or 750,859 bytes in total at 2^3.
- **At blowup 2^2 no private transaction fits in a 1 MB block**; at 2^3 one
  does. Size, not verification time, is the limit that binds: the verification
  budget of 3,000 ms per 30-second block holds 352 proofs at the median time.
- Proofs alone grow the chain by about 3.24 TB a year at 0.1 private
  transactions per second at blowup 2^2 (2.37 TB at 2^3).

The block size limit is not decided here.

## What the benchmark did not cover

- **No real phone.** The phone figures are an emulation: the CPU of the Mac
  Studio throttled 4x. They do not reproduce a phone's memory, thermal limits or
  browser build. A real mid-range phone may be slower.
- **No threaded build.** Only the single-thread WebAssembly build was run.
- **Fewer sessions than planned.** 3 to 4 sessions per configuration instead of
  5, because the run was stopped early with enough evidence.
- **One browser.** Chrome only, build 155.0.8059.80 on macOS 27.0.1.
- **No verification in the Go node.** Native verification was measured with the
  Rust verifier on one high-end machine. Verification in the Go node, and on a
  typical node, is the work of the verification path and is not measured here.
- **The fixed proof length is not proven.** Padding used the largest proof of
  10 runs; the largest length the encoding can produce was not measured.
- **The proven security figure.** In the historical benchmark runs above, only
  the conjectured estimate reached 128 bits (under the up-to-capacity
  proximity-gap conjecture disproved in November 2025, ePrint 2025/2046); the
  best proven figure was 72 at blowup 2^2 with 57 queries and 80 classical / 40
  quantum at blowup 2^3 with 43 queries. The shipped standalone configuration in
  `proofs/src/stark.rs` now gates on and meets >= 128 proven classical / >= 64
  proven quantum bits at blowup 2^4, 62 queries, degree-8 extension, while
  whole-bundle proven security before mainnet remains tracked in
  [the scale security argument](../scale/security.md).
- **The rest of a transaction.** The chain figures count only the proof and
  its public inputs, not the transaction's other fields, the encrypted note or
  the block header.

## What would reverse this decision

- A run on a real mid-range phone, or with the threaded build, misses the
  10-second target for Keccak-256.
- A flaw is found in the pinned revision's zero-knowledge, soundness or
  security estimate code, or a later revision needed for a fix fails the same
  tests.
- The Go node cannot verify the proof natively within the verification budget
  on a typical node.
- The block size limit cannot carry proofs of this size, and blowup 2^3 does
  not close the gap.
- A cryptanalytic result weakens Keccak-256 below the 128-bit level.

The sources are the [results](../benchmarks/results.md) and the
[raw records](../benchmarks/results/).
