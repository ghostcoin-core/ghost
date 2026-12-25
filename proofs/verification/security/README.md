# Mechanized cryptographic security reductions

This directory formalizes the concrete-security game-hopping reductions and
exact rational advantage calculus for Ghost's core cryptographic claims
(`S1`–`S6`, `S6r`, `A1`–`A2`, `B0a`–`B3`, `Z1`–`Z2`, and `R1`–`R4`). Every
bound is verified in Lean 4 using exact non-negative rational arithmetic
(`Adv := num / den`, `0 < den`), with zero floating-point arithmetic, zero
`sorry`, zero `native_decide`, and zero custom axioms.

## Modules

- [SecurityPins.lean](SecurityPins.lean) (generated and checked byte-for-byte
  by [project.py](project.py)): pins the SHA-256 digests of `proofs/src/hash.rs`
  and the five source specifications (`docs/threat-model.md`,
  `docs/scale/bundle-security.md`, `docs/spec/02-proof-statements.md`,
  `docs/spec/09-quantum-safe-accounts.md`, and
  `docs/spec/10-private-reveal-policies.md`) and extracts the domain tags
  (including the shared `ghost/empty-leaf/v1` tag) together with tree depths,
  `DATA_RESERVE`, Guard floors, and signature scheme codes.
- [Advantage.lean](Advantage.lean): exact non-negative rational advantage
  type `Adv` with addition, multiplication, query-count scaling, exact order
  and equivalence, triangle inequality (`dist_triangle`), finite-list union
  bound (`unionBound`, `unionBound_uniform`), birthday collision bound
  (`birthday`), and the game-hopping chain lemmas (`hopChain`,
  `hopChain_bounded`, `hopChain_uniform`, `hopChain_leftRight`).
- [Primitives.lean](Primitives.lean): explicit `CryptoAssumptions` structure
  naming every underlying primitive bound (`keccakColl`, `keccakPre`,
  `sha3Prf`, `aeadInd`, `mldsaEuf`, `slhdsaEuf`, `starkExtract`, `starkZk`,
  `starkSimExt`, `poseidon2Coll`, `recExtract`), constructive domain-separated
  collision witnesses (`HashCollision`), and inductive depth-parameterized
  Merkle path binding (`merklePathBinding` yielding `33 * keccakColl` at depth
  32 and `41 * keccakColl` at depth 40).
- [CoinSecurity.lean](CoinSecurity.lean):
  - `S1` Membership (`s1_membership`): `≤ starkExtract + 33 * keccakColl`.
  - `S2` One marker per commitment (`s2_constructive_collision`,
    `s2_one_marker_per_commitment`): constructive Keccak collision,
    `≤ keccakColl`.
  - `S3` Unauthorized ordinary spend (`s3_uncorrupted_ordinary_spend`,
    `s3_guard_words_only_spend`): both uncorrupted target and Guard
    words-only exposure bounded by
    `≤ starkSimExt + sha3Prf + keccakPre + keccakColl`.
  - `S5` Rule and type binding (`s5_nonzero_rule_forces_override`,
    `s5_zero_override_collision`, `s5_rule_binding`,
    `s5_cross_type_constructive`, `s5_cross_type_binding`): rule enforcement
    `≤ starkExtract + 2 * keccakColl` and unconditional cross-type collision
    `≤ keccakColl`.
- [PrivacyGame.lean](PrivacyGame.lean):
  - `S4` Spend unlinkability (`s4_unlinkability`) over `q` retry/reproof
    rounds via explicit hops (two-key SHA3-256 PRF replacement, 72-bit
    birthday nonce-prefix collision `q * (q - 1) / (2 * 2^72)` plus
    ChaCha20-Poly1305 IND-CPA/key-privacy, and a `q`-step multi-proof ZK
    hybrid ending in a bit-independent ideal world):
    `≤ 2 * sha3Prf + q * (q - 1) / (2 * 2^72) + aeadInd + q * starkZk`.
  - Explicit `S4TranscriptScope` records in the theorem types that public
    amount, timing, and network-layer correlation lie outside the
    cryptographic transcript.
- [DataPolicySecurity.lean](DataPolicySecurity.lean):
  - `S6` Content-fingerprint binding (`s6_content_fingerprint_binding`):
    `≤ starkExtract + 33 * keccakColl + keccakPre`.
  - `S6` Holding unspentness (`ordered_gap_excludes_member`,
    `s6_holding_unspentness`): against an authentic 40-level ordered
    marker-set snapshot, `≤ starkExtract + 41 * keccakColl`.
  - `S6r` Holding proof reuse (`s6r_context_change_collision`,
    `s6r_holding_proof_reuse`, `s6r_adaptive_holding_reuse`): altering
    verifier ID, chain domain, or challenge reduces to binding collision plus
    transcript soundness.
  - `A1` Policy action outer debit (`a1_calldata_collision`,
    `a1_policy_action_outer_debit`): words-only attacker without `stop_root`
    bounded by `≤ starkSimExt + keccakPre + keccakColl`.
  - `A2` Guard release and cancel (`a2_guard_release_enforced`,
    `a2_blocks_alone_insufficient`, `a2_seconds_alone_insufficient`,
    `a2_guard_cancel_enforced`, `a2_words_only_cancel_bound`): enforces both
    the 8,640-block and 259,200-second floors, exact destination, exact
    post-debit recommit, and words-only cancel resistance.
- [BranchSecurity.lean](BranchSecurity.lean):
  - `B0a`–`B3` Backing composition (`b3_shared_hidden_balance_trace`,
    `b3_whole_branch_security`, `b3_with_bundles_security`,
    `b3_bundle_cutoff_requires_recExtract`): composes `B0a`, `B0b`, `B1`, and
    `B2` to preserve `total_in - total_out = sum(unassigned coins) + DATA_RESERVE * count(unassigned data)` across any `T`-transaction standalone branch except with probability `≤ T * (starkExtract + 34 * keccakColl)`, and enforces the explicit `R2` bundle cutoff (`recExtract + poseidon2Coll`) whenever applied recursive bundles appear.
  - `Z1`–`Z2` Whole-branch authorization (`z1_whole_branch_coin_auth`,
    `z2_whole_branch_data_auth`): adaptive whole-branch coin and two-win data
    reveal/revoke authorization across `T` steps.
  - `R1`–`R4` Recursive roots (`r1_ordered_list_collision`,
    `r1_ordered_root_inputs`, `r2_private_bundle_backing`,
    `r3_public_root_signatures`, `r4_authorization_exact`,
    `r4_sunset_blocks_hybrid_ml`, `r4_registered_account_auth`,
    `r4_slh_rescue_auth`): ordered Poseidon2 root binding, private bundle
    backing, public-root ML-DSA authenticity
    (`≤ recExtract + mldsaEuf + keccakColl`), `ghost/key-mldsa-tr/v1` /
    SHAKE256 `tr` match, scheme match, rescue sunset enforcement disabling
    `0x0003` at and after sunset, and SLH-DSA rescue authorization.
- [SecurityExamples.lean](SecurityExamples.lean): exact rational bound
  checks, Guard and R4 boundary checks, and a four-step `B3` sound trace.

## Scope and assumptions

Lean verifies every reduction step, constructive collision witness,
game-hopping inequality, deterministic ledger invariant, and exact rational
bound algebra. Every cryptographic hardness parameter in `CryptoAssumptions`
remains an explicit theorem hypothesis, not a proved primitive bound:

- Proof-system extraction (`starkExtract`, `recExtract`), multi-theorem
  zero-knowledge (`starkZk`), simulation-extractability (`starkSimExt`), hash
  security (`keccakColl`, `keccakPre`, `sha3Prf`, `poseidon2Coll`), AEAD
  indistinguishability (`aeadInd`), and post-quantum signature unforgeability
  (`mldsaEuf`, `slhdsaEuf`) are explicit inputs.
- As documented in `docs/scale/bundle-security.md`, three-layer recursive
  extraction (`recExtract`) and Poseidon2 cryptanalysis remain open
  obligations; `B3` and `R2` keep that dependency explicit so no branch claim
  can cross an applied recursive bundle without charging `recExtract`.
- Public amount matching, wall-clock timing, endpoint query patterns, and
  network-layer metadata are explicitly outside `S4`'s cryptographic
  transcript bound.
- Implementation correspondence between these abstract games and the compiled
  Rust/Go binaries is covered separately by the constraint, wire, and ledger
  verification directories in `proofs/verification/`.

## Reproduce

With Lean 4.24.0 and Python 3 on `PATH`, run from the repository root:

```sh
python3 proofs/verification/security/project.py
python3 proofs/verification/security/check.py
```

`project.py` verifies the six pinned source SHA-256 digests and compares
[SecurityPins.lean](SecurityPins.lean) byte-for-byte. `check.py` compiles all
eight modules with `-DwarningAsError=true`, scans for zero `sorry`, zero
custom `axiom` declarations, and zero `native_decide`, verifies every
`#print axioms` report uses only `propext`, `Classical.choice`, and
`Quot.sound`, and confirms that Lean's kernel rejects all 14 negative
controls.
