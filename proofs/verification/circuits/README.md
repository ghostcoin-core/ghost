# Full-Circuit Symbolic AIR Verification

This directory contains a standalone symbolic AIR exporter and Lean 4 formalization covering the full-height constraint systems of Ghost's seven Keccak-based statement AIRs, the Poseidon2 width-24 recursive layer AIR, and the ML-DSA-44 verification circuit.

## What Is Verified

1. **Pinned Symbolic AIR Export (`project.py`, `project_circuits.rs`)**
   - Verifies exact SHA-256 digests of 23 pinned Rust source files under `proofs/src/` (statement AIRs, schedule builder, binding layouts, recursive layer tables, Poseidon2 width-24 AIR, and ML-DSA-44 verification tables).
   - Stages a copy of `proofs/` inside an isolated temporary directory, runs `cargo test --locked --lib`, matches every `p3_air::symbolic::get_symbolic_constraints` equation, periodic table entry, byte target, and limb tie 1-to-1 across all seven `Statement::ALL` AIRs plus all 426 symbolic equations of the Poseidon2 width-24 AIR, pins canonical symbolic-expression AST digests (including production LogUp extension lookup constraints and all supported `Wires`/`Arith` lane widths `1..=64`) for all five recursive layer tables and all ten ML-DSA-44 tables, and compares the exported `CircuitLayout.lean` and `ScheduleSpecs.lean` byte-for-byte against the checked-in copies.

2. **24-Round Keccak-f[1600], Multi-Block Sponge Chaining, and Full-Height Bridge**
   - `FieldArith.lean`: BabyBear (`p = 2013265921`) integral-domain law, boolean decomposition, bit packing, Keccak theta parity cubic soundness/completeness, 96-bit natural-number conservation, nonzero switch inverse law, and 256-bit big-endian borrow subtraction ordering.
   - `KeccakRound.lean`: 24-round Keccak-f[1600] over 5x5 lanes in 16-bit limbs (theta, rho, pi, chi, iota, round-index flags `step_flags`), proving both soundness (`keccakBlock_sound`) and completeness (`honestKeccak_sat`).
   - `SpongeChain.lean`: First-block zero-capacity absorption, multi-block bit-XOR continuation with capacity carry, and injective Keccak-256 `0x01..0x80` padding (`spongeChain_sound`, `paddedHash_sound`).
   - `KeccakBridge.lean`: Full power-of-two height bridge (`H = 2048` / `4096`) covering scheduled permutations, arbitrary satisfying filler permutations, trailing rows, non-wrapping row `H - 1 -> 0` transition boundaries (`wraparound_breaks_stepFlags`), carried witness invariance across all rows (`carried_invariant`), Merkle chain extraction (`merkleChain_sound`), and filler/tail isolation (`filler_tail_isolation`).

3. **Unified Statement Soundness (`L1-L7`) and Honest Trace Completeness (`C1`)**
   - `CrossType.lean`: Unconditional cross-type disjointness (`L7_crossType_disjoint`) showing that opening the same commitment digest as both a coin commitment and a data commitment yields two distinct tagged Keccak inputs with equal output, plus pairwise disjointness across all 22 domain tags and all 7 binding tags.
   - `FullStatements.lean`: Unified `L1-L6` theorem (`coinRevealV2_L1_L6`) from a single trace decoder over independently supplied `fields : Fin 623 -> Nat` and `digest : Fin 32 -> Nat` for `CoinRevealV2`: input opening (`L1`), 32-level ordered Merkle path (`L2`), public marker (`L3`), remainder opening and 96-bit conservation `input = out + remainder + fee` (`L4`), fixed discriminator bytes and 623-byte binding digest (`L5`), and plain-vs-override rule switch (`L6`).
   - `AllStatements.lean`: Full-height trace soundness theorems for the remaining six statements (`coinRevealV1_sound`, `dataReveal_sound`, `dataHold_sound`, `dataHold_dataReveal_shared_marker`, `policyReveal_sound`, `knowAction_sound`, `knowPreimage_sound`), including 40-level ordered marker-set non-membership (`low < marker` and `marker < next \/ next = 0`) and `PolicyReveal` zero-remainder enforcement.
   - `HonestTrace.lean`: Independent mathematical witness specification (`HonestWitness`) and constructive full-height trace builder (`buildHonestTrace`), proving `C1` completeness (`honestTrace_C1_complete`) and concrete corollaries for all seven statements.

4. **Recursive Poseidon2 and ML-DSA-44 Circuit Constraints**
   - `RecursiveAir.lean`: Width-24 BabyBear Poseidon2 AIR (8 full rounds + 21 partial rounds, `x^7` S-box decomposition, fast-vs-lane 4x4 MDS equivalence, row soundness and completeness), layer-tag injectivity, active-prefix monotonicity, running-digest folding, recursive chain binding, and LogUp wire-bus soundness.
   - `MldsaAir.lean`: FIPS 204 ML-DSA-44 verification circuit constraints: infinity-norm bound `|z| < gamma1 - beta` (soundness and completeness), NTT butterfly and MAC arithmetic mod `q = 8380417`, matrix expansion rejection sampling, `t1` unpacking, hint bit/weight verification (`<= omega = 80`), `ghost/tx/v1` framing injectivity, and slot-level key-identity binding (`tr = SHAKE256(pk, 32)`).

5. **Kernel Integrity and Negative Controls (`check.py`)**
   - Runs `project.py`, audits all 12 `.lean` modules to forbid `sorry`, `admit`, custom `axiom`, and `native_decide`, compiles every module with `-DwarningAsError=true`, verifies via `#print axioms` that all 101 audited theorems depend only on `{propext, Classical.choice, Quot.sound}`, and runs 14 `must_reject` negative/mutation controls (mutating exported `ScheduleSpecs.lean` and `CircuitLayout.lean` files as well as semantic boundary assertions).

## Files

| File | Role |
| --- | --- |
| `project_circuits.rs` | Rust symbolic AIR constraint verifier and Lean exporter |
| `project.py` | SHA-256 pin checker and isolated Cargo runner for `project_circuits.rs` |
| `check.py` | Full end-to-end verifier (export, static audit, Lean build, axiom check, 14 negative controls) |
| `CircuitLayout.lean` | Generated geometry, column offsets, domain tags, Poseidon2, and ML-DSA-44 constants |
| `ScheduleSpecs.lean` | Generated permutation schedules, byte runs, limb ties, and flags for all 7 statements |
| `FieldArith.lean` | BabyBear arithmetic, bit packing, theta cubic, conservation, switch, and borrow ordering |
| `KeccakRound.lean` | Full 24-round Keccak-f[1600] AIR soundness and completeness |
| `SpongeChain.lean` | Multi-block sponge absorption, capacity carry, and Keccak-256 padding |
| `KeccakBridge.lean` | Full-height (`2048`/`4096`-row) trace bridge, carried invariance, and filler/tail isolation |
| `CrossType.lean` | `L7` cross-type disjointness and domain/binding tag separation |
| `FullStatements.lean` | Schedule-driven extractors and unified `L1-L6` soundness for `CoinRevealV2` |
| `AllStatements.lean` | Full-height soundness for the remaining six statement AIRs |
| `HonestTrace.lean` | `C1` honest trace completeness for all seven statements |
| `RecursiveAir.lean` | Poseidon2 width-24 AIR and recursive layer verifier constraints |
| `MldsaAir.lean` | ML-DSA-44 verification table constraints and key-identity binding |

## Reproduction

Ensure `cargo` (Rust toolchain matching `proofs/Cargo.lock`), `python3`, and Lean `4.24.0` (`lean` on `PATH`) are installed, then run from the repository root:

```bash
python3 -B proofs/verification/circuits/project.py
python3 -B proofs/verification/circuits/check.py
```

`check.py` invokes `project.py` internally, compiles all 12 Lean modules in a clean temporary directory, checks axioms for all required theorems, and executes all 14 negative/mutation controls. Passing a directory path (`python3 -B proofs/verification/circuits/check.py <work_dir>`) preserves intermediate build artifacts in `<work_dir>`.

## Scope and Trust Boundary

- **Proved in Lean**: Algebraic soundness and honest-witness completeness of the exported AIR constraint equations over canonical BabyBear traces (`p = 2013265921`) across all seven `Statement::ALL` Keccak AIRs (`L1-L7` and `C1`), full 24-round Keccak-f[1600] and sponge chaining across power-of-two trace heights, all 426 symbolic row equations of the Poseidon2 width-24 AIR, and per-table algebraic laws for the recursive layer and ML-DSA-44 tables (whose exact `p3_batch_stark` symbolic-expression AST digests are pinned into `CircuitLayout.lean`).
- **Assumed outside this proof**: Cryptographic collision/preimage resistance of Keccak-256, SHAKE128/SHAKE256, and Poseidon2; Plonky3 FRI/PCS and BabyBear extension-field STARK soundness (zero-knowledge, Fiat-Shamir transcript security, low-degree testing); equation-level correspondence between upstream `p3_keccak_air::KeccakAir` (whose exact symbolic AST digest is pinned in `CircuitLayout.lean`) and the modeled 24-round FIPS 202 equations in `KeccakRound.lean`; full equation-level correspondence between the 5 recursive layer / 10 ML-DSA-44 batch-STARK tables and the algebraic table models in `RecursiveAir.lean` / `MldsaAir.lean` (including cross-table ML-DSA key-identity and challenge wiring, assumed as explicit premises in `mldsa_slot_sound`); correctness of `rustc`, `p3-air`, and the Lean 4 kernel; and Rust prover/verifier orchestration outside the pinned AIR/schedule/table modules.
