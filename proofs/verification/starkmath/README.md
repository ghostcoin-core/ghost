# BabyBear extension algebra, DEEP/FRI lemmas and STARK security gates

This standalone Lean 4 verification package checks the finite-field algebra,
univariate polynomial DEEP quotient identity, arity-2 FRI folding identities,
standalone STARK security-gate arithmetic and recursive-bundle obligation gate
used by Ghost's proof system. Every proof checks against the Lean 4.24.0 kernel
with `-DwarningAsError=true`, no external library, no `sorry`, no `admit`, no
`native_decide`, and no custom axioms (only `propext`, `Classical.choice` and
`Quot.sound`).

## What is checked

- [StarkParams.lean](StarkParams.lean) — Numeric parameters and open-obligation
  flags extracted by [project.py](project.py) from the SHA-256-pinned sources
  (`proofs/src/stark.rs`, `proofs/src/scale.rs`, `proofs/src/layers/security.rs`,
  `proofs/src/layers/mod.rs`, `docs/scale/bundle-security.md`, and
  `proofs/verification/FieldLaw.lean`) plus the pinned `p3-baby-bear` revision
  in `proofs/Cargo.toml`.
- [BabyBearField.lean](BabyBearField.lean) — Proves primality of the BabyBear
  order `p = 2013265921 = 15 * 2^27 + 1` from scratch via Fermat's Little
  Theorem and Proth's criterion, two-adicity (`2^27 | p - 1`), field ring and
  multiplicative-inverse axioms (`a * inv a = 1` for `a ≠ 0`, zero-product law),
  canonical byte-embedding injectivity (`b < 256 -> b < p`), Montgomery
  constants and round-trip (`R = 2^32 mod p`, `R * R_inv = 1`,
  `p * mu = 1 mod 2^32`), quadratic non-residue proofs for `W = 11` and `-W`, the `2^27`-th primitive
  root of unity, and bijectivity of the Poseidon2 S-box `x^7`.
- [BabyBearExt8.lean](BabyBearExt8.lean) — Formalizes the degree-8 binomial
  extension `EF8 = F_p[X] / (X^8 - 11)` (`W = 11` from pinned `p3-baby-bear`).
  Proves all commutative ring axioms, equivalence with the coordinate
  convolution in `proofs/src/layers/tables.rs`, base-field embedding
  homomorphism and injectivity, exact multiplicative inverse via the 3-level
  quadratic norm tower (`F_p -> F_p[X^4] -> F_p[X^2] -> F_p[X]`), zero-product
  law, and exact challenge-space bounds `2^247 < p^8 < 2^248`.
- [PolyDeep.lean](PolyDeep.lean) — Formalizes univariate polynomials over any
  `StarkField` (instantiated for both `BB` and `EF8`), Horner evaluation,
  polynomial addition/subtraction/scaling/multiplication, and the DEEP quotient
  (polynomial remainder/factor) theorem: `eval f z = y` if and only if there
  exists a unique quotient `q` with `deg(q) < deg(f)` such that
  `f(X) - y = (X - z) * q(X)`, together with the pointwise evaluation identity
  matching `proofs/src/layers/pcs.rs`.
- [FriFold.lean](FriFold.lean) — Formalizes the even/odd polynomial split
  `f(x) = f_even(x^2) + x * f_odd(x^2)` and arity-2 FRI fold
  `fold(f, beta) = f_even + beta * f_odd`. Proves both the
  multiplication-cleared identity
  `2 * x * fold(f, beta)(x^2) = x * (f(x) + f(-x)) + beta * (f(x) - f(-x))`
  for all `x` and the verifier division form for `x ≠ 0` matching
  `proofs/src/layers/pcs.rs`, low-degree preservation
  (`deg(f) < 2 * d -> deg(fold(f, beta)) < d`), and multi-round induction down
  to a constant final polynomial (`deg < 1`, matching `log_final_poly_len = 0`
  and `max_log_arity = 1`).
- [SecurityGate.lean](SecurityGate.lean) — Proves exact integer and
  power-of-two security-gate bounds (zero floating point):
  - Shipped standalone v2 (`log_blowup = 4`, `62` queries, `16+16` grinding
    counted at half, Keccak-256, 5-element salts) passes 128-bit classical and
    64-bit quantum proven gates in both zero-slack Johnson arithmetic (`132`
    classical, `70` quantum, `66` conservative crate-quantum) and exact
    BCIKS Theorem 8.3 finite-slack (`m = 16`).
  - Historical v1 (`log_blowup = 3`, `43` queries) passes the old conjectured
    floor (`129 >= 128`) yet mathematically fails the proven 128/64 gate even
    with zero Johnson slack (`72.5 < 128` classical, `40.25 < 64` quantum).
  - Half-grinding discipline: `61` queries with `10`-bit grinding fails the
    proven gate under half-grinding (`127 < 128`) while passing only if
    grinding is wrongly counted at full (`132 >= 128`).
  - Scale-layer shapes (`WIDE`: blowup `2^3`, `96` queries; `SHRINK`: blowup
    `2^5`, `56` queries) satisfy `> 147 / > 77` and `> 145 / > 76` query bits
    under exact BCIKS `m = 16` arithmetic.
- [BundleBudget.lean](BundleBudget.lean) — Proves exact rational union-bound
  accounting and the recursive whole-bundle proven gate:
  - A 256-bit Keccak digest alone caps any bundle with positive residual error
    strictly below 128 classical bits (`2^(-128) + eps > 2^(-128)`).
  - A 9-element BabyBear Poseidon2 digest satisfies `2^278 < p^9 < 2^279`,
    giving `p^9 > (2^139)^2` (`> 139` classical collision bits) and
    `p^9 > (2^92)^3` (`> 92` quantum hash bits), avoiding the 128-bit digest
    cap, whereas an 8-element digest falls below 124 classical collision bits.
  - Union over `N` proofs shifts per-proof requirements by `log2(N)`:
    `2^11 < 3,612 < 2^12` for the worst-case design bundle (`3,500` leaves,
    `110` batches, `1` root, `1` shrink) and `2^8 < 263 < 2^9` for the stage-2
    production shape (`232` leaves, `29` batches, `1` root, `1` shrink).
  - Reproduces in exact arithmetic why per-proof 139-bit collision capping
    fails over 3,612 proofs (`< 128`), why double-halving quantum bits fails
    over 3,612 proofs (`< 64`), and why the uncapped query plus single-digest
    union bound passes numerically (`< 2^(-135)` classical, `< 2^(-65)`
    quantum).
  - Proves `wholeBundleProven` returns `true` if and only if all numerical
    bounds pass and all five mathematical obligations recorded in
    `docs/scale/bundle-security.md` are explicitly discharged, and proves
    `wholeBundleProven currentBundleGate = false` today because all five
    obligations remain open.

## Scope and assumptions

This package verifies algebra, polynomial/FRI identities, and exact gate and
union-bound arithmetic. It does **not** prove cryptographic soundness of the
complete STARK or recursive bundle. In particular, all five proof obligations
listed in `docs/scale/bundle-security.md` remain open and outside this package:

1. Soundness of recursion with Poseidon2 arithmetized inside the circuit
   (classically and in the quantum random oracle model).
2. Composable knowledge extraction across the batch, root, and shrink layers.
3. Round-by-round soundness of the full pinned Plonky3 batch-STARK IOP
   (including LogUp lookups, preprocessed columns, hiding FRI, and single-challenge
   power batching).
4. Checked theorem numbers from the cited literature (ePrint 2021/582,
   ePrint 2022/1216, ePrint 2019/834) and the batching composition with
   BCIKS Lemma 8.2.
5. Published cryptanalysis of width-24 BabyBear Poseidon2 (8 full rounds,
   21 partial rounds, `x^7` S-box, rate 15, capacity 9).

Correctness of the Rust implementation in `proofs/`, Plonky3's prover/verifier
and estimator crates, Keccak-256 and Poseidon2 hardness assumptions, and the
Lean kernel itself remain external assumptions.

## Reproduction

With Lean 4.24.0 (`lean`) and Python 3 on `PATH`, run from the repository root:

```sh
WORK=$(mktemp -d)
python3 -B proofs/verification/starkmath/project.py "$WORK"
python3 -B proofs/verification/starkmath/check.py "$WORK"
rm -rf "$WORK"
```

Alternatively, `python3 -B proofs/verification/starkmath/check.py` with no
arguments runs parameter extraction and all kernel checks (111 theorems and
16 negative controls) in a temporary directory automatically.
