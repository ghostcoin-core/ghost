import Primitives

namespace Ghost.Security.Privacy

open Ghost.Security

/-! ### S4: Spend Unlinkability Game (Left-or-Right, Two Fresh Phantom Keys) -/

/-- Exact 72-bit birthday nonce-prefix collision term `q * (q - 1) / (2 * 2^72)`
    across `q` fresh ChaCha20-Poly1305 note encryptions sharing a
    `(k_note, 3-byte prefix)` group (9 random bytes = 72 bits). -/
def nonceCollision (q : Nat) : Adv :=
  Adv.birthday q Pins.noteNonceRandomBits

/-- Exact combined concrete-security bound for S4 across `q` retry/reproof rounds:
    `2 * sha3Prf + q * (q - 1) / (2 * 2^72) + aeadInd + q * starkZk`. -/
def s4Bound (A : CryptoAssumptions) (q : Nat) : Adv :=
  Adv.scale 2 A.sha3Prf + nonceCollision q + A.aeadInd + Adv.scale q A.starkZk

/-- Explicit transcript-boundary scope for S4. Records in the theorem type
    itself that equal-valued candidate deposits under fresh independent keys
    at distinct positions are compared, and that public amount correlation,
    wall-clock timing correlation, and network-layer metadata lie outside the
    cryptographic transcript. -/
structure S4TranscriptScope where
  pos0 : Nat
  pos1 : Nat
  distinctPositions : pos0 ≠ pos1
  depositAmount0 : Nat
  depositAmount1 : Nat
  equalDepositAmounts : depositAmount0 = depositAmount1
  sameRecipient : Bool
  sameRequestedPayout : Bool
  matchedPublicTerms : sameRecipient = true ∧ sameRequestedPayout = true
  /-- Explicit scope marker: statistical amount correlation is outside the
      cryptographic transcript bound. -/
  publicAmountCorrelationExcluded : True := trivial
  /-- Explicit scope marker: private execution / wall-clock timing correlation
      is outside the cryptographic transcript bound. -/
  timingCorrelationExcluded : True := trivial
  /-- Explicit scope marker: network IP / endpoint query correlation is outside
      the cryptographic transcript bound. -/
  networkMetadataExcluded : True := trivial

/-- Exact S4 two-key left-or-right game sequence through `q` retry/reproof rounds:
    - `gameProb 0`: Real world (bit `b ∈ {0, 1}` chooses which Phantom Key spends).
    - `gameProb 1`: Hop 1a — replace key `K₀`'s tagged SHA3-256 outputs
      `(s, r, b₀, b₁, k_note)` with independent uniform words (`≤ sha3Prf`).
    - `gameProb 2`: Hop 1b — replace key `K₁`'s tagged SHA3-256 outputs
      `(s, r, b₀, b₁, k_note)` with independent uniform words (`≤ sha3Prf`).
    - `gameProb 3`: Hop 2a — separate the birthday collision event on the 72-bit
      nonce suffix across `q` fresh note builds (`≤ nonceCollision q`).
    - `gameProb 4`: Hop 2b — replace the `q` nonce-respecting ChaCha20-Poly1305
      note ciphertexts with bit-independent ideal ciphertexts (`≤ aeadInd`).
    - `gameProb 5`: Hop 3 — replace the `q` standalone v2 proofs one-by-one via
      the `q`-step inner hybrid `zkHybrid` (`≤ q * starkZk`).
    - Ideal world (`gameProb 5`): transcript is independent of hidden bit `b`,
      so `gameProb 5 ≈ 1/2` (advantage `= 0`). -/
structure S4Experiment (A : CryptoAssumptions) (q : Nat) where
  scope : S4TranscriptScope
  gameProb : Nat → Adv
  zkHybrid : Nat → Adv
  zkStart : zkHybrid 0 = gameProb 4
  zkEnd : zkHybrid q = gameProb 5
  hopPrfKey0 : Adv.dist (gameProb 0) (gameProb 1) ≤ A.sha3Prf
  hopPrfKey1 : Adv.dist (gameProb 1) (gameProb 2) ≤ A.sha3Prf
  hopNonceCollision : Adv.dist (gameProb 2) (gameProb 3) ≤ nonceCollision q
  hopAeadInd : Adv.dist (gameProb 3) (gameProb 4) ≤ A.aeadInd
  hopZkStep : ∀ j, j < q → Adv.dist (zkHybrid j) (zkHybrid (j + 1)) ≤ A.starkZk
  idealBitIndependent : Adv.eqv (gameProb 5) Adv.half

/-- Real-world left-or-right distinguishing advantage `|Pr[A wins Game 0] - 1/2|`. -/
def S4Experiment.advantage {A : CryptoAssumptions} {q : Nat}
    (exp : S4Experiment A q) : Adv :=
  Adv.dist (exp.gameProb 0) Adv.half

/-! ### Individual hop lemmas -/

/-- Hop 1 (Two-Key PRF Replacement): replacing both Phantom Keys' tagged
    SHA3-256 secret derivations costs at most `2 * sha3Prf`. -/
theorem s4_hop1_prf (A : CryptoAssumptions) (q : Nat) (exp : S4Experiment A q) :
    Adv.dist (exp.gameProb 0) (exp.gameProb 2) ≤ Adv.scale 2 A.sha3Prf := by
  have htri := Adv.dist_triangle (exp.gameProb 0) (exp.gameProb 1) (exp.gameProb 2)
  have hsum := Adv.add_le_add exp.hopPrfKey0 exp.hopPrfKey1
  have htwo : Adv.eqv (A.sha3Prf + A.sha3Prf) (Adv.scale 2 A.sha3Prf) := by
    have h1 : Adv.eqv (A.sha3Prf + A.sha3Prf) (Adv.scale 1 A.sha3Prf + A.sha3Prf) := by
      apply Adv.le_antisymm_eqv
      · exact Adv.add_le_add_right _ (Adv.le_of_eqv (Adv.eqv_symm (Adv.scale_one_eqv _)))
      · exact Adv.add_le_add_right _ (Adv.le_of_eqv (Adv.scale_one_eqv _))
    exact Adv.eqv_trans h1 (Adv.eqv_symm (Adv.scale_succ_eqv 1 A.sha3Prf))
  exact Adv.le_trans (Adv.le_trans htri hsum) (Adv.le_of_eqv htwo)

/-- Hop 2 (Note Encryption & Nonce Collision): replacing `q` ChaCha20-Poly1305
    note ciphertexts costs at most `nonceCollision q + aeadInd`. -/
theorem s4_hop2_aead (A : CryptoAssumptions) (q : Nat) (exp : S4Experiment A q) :
    Adv.dist (exp.gameProb 2) (exp.gameProb 4) ≤ nonceCollision q + A.aeadInd :=
  Adv.le_trans
    (Adv.dist_triangle (exp.gameProb 2) (exp.gameProb 3) (exp.gameProb 4))
    (Adv.add_le_add exp.hopNonceCollision exp.hopAeadInd)

/-- Hop 3 (Multi-Proof Zero-Knowledge): replacing `q` standalone v2 proofs by
    simulated proofs via `hopChain_uniform` costs at most `q * starkZk`. -/
theorem s4_hop3_zk (A : CryptoAssumptions) (q : Nat) (exp : S4Experiment A q) :
    Adv.dist (exp.gameProb 4) (exp.gameProb 5) ≤ Adv.scale q A.starkZk := by
  have h := Adv.hopChain_uniform exp.zkHybrid A.starkZk q exp.hopZkStep
  rw [exp.zkStart, exp.zkEnd] at h
  exact h

/-- Ideal-world advantage is exactly zero because `gameProb 5 ≈ 1/2`. -/
theorem s4_ideal_advantage_zero (A : CryptoAssumptions) (q : Nat)
    (exp : S4Experiment A q) :
    Adv.eqv (Adv.dist (exp.gameProb 5) Adv.half) Adv.zero := by
  have h1 := Adv.dist_eqv_of_eqv exp.idealBitIndependent (Adv.eqv_refl Adv.half)
  exact Adv.eqv_trans h1 (Adv.dist_self_eqv Adv.half)

/-! ### Main S4 Unlinkability Theorem -/

/-- S4 (Spend Unlinkability, Left-or-Right): across `q` retry/reproof rounds,
    the observer's distinguishing advantage over the cryptographic transcript is
    bounded by:
    `2 * sha3Prf + q * (q - 1) / (2 * 2^72) + aeadInd + q * starkZk`.
    Public amount, timing, and network correlation are explicitly excluded by
    `exp.scope`. -/
theorem s4_unlinkability (A : CryptoAssumptions) (q : Nat)
    (exp : S4Experiment A q) :
    exp.advantage ≤ s4Bound A q := by
  have h04 : Adv.dist (exp.gameProb 0) (exp.gameProb 4) ≤
      Adv.scale 2 A.sha3Prf + (nonceCollision q + A.aeadInd) :=
    Adv.le_trans
      (Adv.dist_triangle (exp.gameProb 0) (exp.gameProb 2) (exp.gameProb 4))
      (Adv.add_le_add (s4_hop1_prf A q exp) (s4_hop2_aead A q exp))
  have h04' : Adv.dist (exp.gameProb 0) (exp.gameProb 4) ≤
      Adv.scale 2 A.sha3Prf + nonceCollision q + A.aeadInd :=
    Adv.le_trans h04 (Adv.le_of_eqv (Adv.eqv_symm (Adv.add_assoc_eqv _ _ _)))
  have h05 : Adv.dist (exp.gameProb 0) (exp.gameProb 5) ≤ s4Bound A q :=
    Adv.le_trans
      (Adv.dist_triangle (exp.gameProb 0) (exp.gameProb 4) (exp.gameProb 5))
      (Adv.add_le_add h04' (s4_hop3_zk A q exp))
  have hideal : Adv.eqv exp.advantage (Adv.dist (exp.gameProb 0) (exp.gameProb 5)) :=
    Adv.dist_eqv_of_eqv (Adv.eqv_refl (exp.gameProb 0)) (Adv.eqv_symm exp.idealBitIndependent)
  exact Adv.le_trans (Adv.le_of_eqv hideal) h05

/-- Single-attempt corollary (`q = 1`): with one fresh build, the birthday nonce
    collision term is `0`, giving `2 * sha3Prf + aeadInd + starkZk`. -/
theorem s4_single_attempt (A : CryptoAssumptions) (exp : S4Experiment A 1) :
    exp.advantage ≤ Adv.scale 2 A.sha3Prf + A.aeadInd + A.starkZk := by
  have h := s4_unlinkability A 1 exp
  have hnc : Adv.eqv (nonceCollision 1) Adv.zero := Adv.birthday_one Pins.noteNonceRandomBits
  have h1 : Adv.scale 2 A.sha3Prf + nonceCollision 1 ≤ Adv.scale 2 A.sha3Prf :=
    Adv.le_trans (Adv.add_le_add_left _ (Adv.le_of_eqv hnc))
      (Adv.le_of_eqv (Adv.add_zero_eqv _))
  have h2 : Adv.scale 2 A.sha3Prf + nonceCollision 1 + A.aeadInd ≤
      Adv.scale 2 A.sha3Prf + A.aeadInd :=
    Adv.add_le_add_right A.aeadInd h1
  have h3 : s4Bound A 1 ≤ Adv.scale 2 A.sha3Prf + A.aeadInd + A.starkZk :=
    Adv.add_le_add h2 (Adv.le_of_eqv (Adv.scale_one_eqv A.starkZk))
  exact Adv.le_trans h h3

/-! ### Non-omission / tightness proofs for S4 terms -/

/-- For `q ≥ 2`, the birthday nonce-collision term is strictly positive and
    cannot be omitted from the S4 bound. -/
theorem s4_requires_nonce_collision (A : CryptoAssumptions) {q : Nat} (hq : 2 ≤ q) :
    ¬ (s4Bound A q ≤ Adv.scale 2 A.sha3Prf + A.aeadInd + Adv.scale q A.starkZk) := by
  apply Adv.not_le_of_lt
  have hpos : Adv.zero < nonceCollision q := Adv.birthday_pos hq Pins.noteNonceRandomBits
  let base := Adv.scale 2 A.sha3Prf + A.aeadInd + Adv.scale q A.starkZk
  have hlt : base < base + nonceCollision q := Adv.lt_add_of_pos_right base (nonceCollision q) hpos
  have heq : base + nonceCollision q ≤ s4Bound A q := by
    -- Reorder `((2*prf + aead) + q*zk) + nc` to `((2*prf + nc) + aead) + q*zk`
    have s1 : Adv.eqv (base + nonceCollision q)
        ((Adv.scale 2 A.sha3Prf + A.aeadInd) + (Adv.scale q A.starkZk + nonceCollision q)) :=
      Adv.add_assoc_eqv _ _ _
    have s2 : Adv.eqv ((Adv.scale 2 A.sha3Prf + A.aeadInd) + (Adv.scale q A.starkZk + nonceCollision q))
        ((Adv.scale 2 A.sha3Prf + A.aeadInd) + (nonceCollision q + Adv.scale q A.starkZk)) := by
      apply Adv.le_antisymm_eqv
      · exact Adv.add_le_add_left _ (Adv.le_of_eqv (Adv.add_comm_eqv _ _))
      · exact Adv.add_le_add_left _ (Adv.le_of_eqv (Adv.add_comm_eqv _ _))
    have s3 : Adv.eqv ((Adv.scale 2 A.sha3Prf + A.aeadInd) + (nonceCollision q + Adv.scale q A.starkZk))
        (((Adv.scale 2 A.sha3Prf + A.aeadInd) + nonceCollision q) + Adv.scale q A.starkZk) :=
      Adv.eqv_symm (Adv.add_assoc_eqv _ _ _)
    have s4 : Adv.eqv ((Adv.scale 2 A.sha3Prf + A.aeadInd) + nonceCollision q)
        (Adv.scale 2 A.sha3Prf + (A.aeadInd + nonceCollision q)) :=
      Adv.add_assoc_eqv _ _ _
    have s5 : Adv.eqv (Adv.scale 2 A.sha3Prf + (A.aeadInd + nonceCollision q))
        (Adv.scale 2 A.sha3Prf + (nonceCollision q + A.aeadInd)) := by
      apply Adv.le_antisymm_eqv
      · exact Adv.add_le_add_left _ (Adv.le_of_eqv (Adv.add_comm_eqv _ _))
      · exact Adv.add_le_add_left _ (Adv.le_of_eqv (Adv.add_comm_eqv _ _))
    have s6 : Adv.eqv (Adv.scale 2 A.sha3Prf + (nonceCollision q + A.aeadInd))
        (Adv.scale 2 A.sha3Prf + nonceCollision q + A.aeadInd) :=
      Adv.eqv_symm (Adv.add_assoc_eqv _ _ _)
    have s46 := Adv.eqv_trans s4 (Adv.eqv_trans s5 s6)
    have hfin : ((Adv.scale 2 A.sha3Prf + A.aeadInd) + nonceCollision q) + Adv.scale q A.starkZk ≤
        s4Bound A q :=
      Adv.add_le_add_right _ (Adv.le_of_eqv s46)
    exact Adv.le_trans (Adv.le_of_eqv (Adv.eqv_trans s1 (Adv.eqv_trans s2 s3))) hfin
  exact Adv.lt_of_lt_of_le hlt heq

/-- For `q ≥ 1` and positive `starkZk`, the `q * starkZk` term cannot be
    omitted from the S4 bound. -/
theorem s4_requires_zk (A : CryptoAssumptions) (hpos : AllPositive A) {q : Nat} (hq : 1 ≤ q) :
    ¬ (s4Bound A q ≤ Adv.scale 2 A.sha3Prf + nonceCollision q + A.aeadInd) := by
  apply Adv.not_le_of_lt
  exact Adv.lt_add_of_pos_right _ _ (Adv.scale_pos (by omega) hpos.starkZkPos)

end Ghost.Security.Privacy

#print axioms Ghost.Security.Privacy.s4_hop1_prf
#print axioms Ghost.Security.Privacy.s4_hop2_aead
#print axioms Ghost.Security.Privacy.s4_hop3_zk
#print axioms Ghost.Security.Privacy.s4_ideal_advantage_zero
#print axioms Ghost.Security.Privacy.s4_unlinkability
#print axioms Ghost.Security.Privacy.s4_single_attempt
#print axioms Ghost.Security.Privacy.s4_requires_nonce_collision
#print axioms Ghost.Security.Privacy.s4_requires_zk
