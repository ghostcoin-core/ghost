import Primitives
import CoinSecurity

namespace Ghost.Security.Branch

open Ghost.Security

/-! ### B0a–B3: Backing Composition & Shared Hidden Balance -/

/-- Exact natural-number sum of a list of coin amounts. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [List.cons_append, listSum, ih, Nat.add_assoc]

/-- Branch hidden-pool accounting state reconciling `total_in`, `total_out`,
    unassigned funded coin occurrences, unassigned funded data occurrences,
    and open policy escrow. -/
structure BranchLedger where
  totalIn : Nat
  totalOut : Nat
  unassignedCoins : List Nat
  unassignedDataCount : Nat
  escrowTotal : Nat
deriving DecidableEq, Repr

def BranchLedger.genesis : BranchLedger :=
  ⟨0, 0, [], 0, 0⟩

/-- B3 Shared Hidden Balance invariant:
    `total_out ≤ total_in` and
    `total_in - total_out = sum(unassigned coin amounts) + DATA_RESERVE * count(unassigned data)`. -/
def SharedHiddenBalance (L : BranchLedger) : Prop :=
  L.totalOut ≤ L.totalIn ∧
  L.totalIn - L.totalOut =
    listSum L.unassignedCoins + Pins.dataReserve * L.unassignedDataCount

theorem b3_genesis_balanced : SharedHiddenBalance BranchLedger.genesis := by
  simp [SharedHiddenBalance, BranchLedger.genesis, listSum]

/-- Sound ledger transitions covered by B0a, B0b, B1, and B2. -/
inductive SoundStep : BranchLedger → BranchLedger → Prop where
  /-- B0b: paid coin deposit (`0x52` or `0x57`). -/
  | coinDeposit (L : BranchLedger) (v : Nat) :
      SoundStep L
        { L with
          totalIn := L.totalIn + v
          unassignedCoins := v :: L.unassignedCoins }
  /-- B0b: paid data deposit (`0x52` or `0x57`) funding `DATA_RESERVE`. -/
  | dataDeposit (L : BranchLedger) :
      SoundStep L
        { L with
          totalIn := L.totalIn + Pins.dataReserve
          unassignedDataCount := L.unassignedDataCount + 1 }
  /-- B0b: escrow recommit moving `r` from open escrow back to hidden coins. -/
  | escrowRecommit (L : BranchLedger) (r : Nat) (hr : r ≤ L.escrowTotal) :
      SoundStep L
        { L with
          totalIn := L.totalIn + r
          unassignedCoins := r :: L.unassignedCoins
          escrowTotal := L.escrowTotal - r }
  /-- B1: applied ordinary coin spend opening a previously unassigned coin
      of amount `v = out + rem + fee`. -/
  | ordinaryCoinSpend (L : BranchLedger) (pre post : List Nat)
      (v out rem fee : Nat)
      (hmem : L.unassignedCoins = pre ++ v :: post)
      (hcons : v = out + rem + fee) :
      SoundStep L
        { L with
          totalOut := L.totalOut + (out + fee)
          unassignedCoins := pre ++ rem :: post }
  /-- B1: applied policy reveal opening a previously unassigned coin of
      amount `v = out + fee` with zero remainder and `out` entering escrow. -/
  | policyReveal (L : BranchLedger) (pre post : List Nat)
      (v out fee : Nat)
      (hmem : L.unassignedCoins = pre ++ v :: post)
      (hcons : v = out + fee) :
      SoundStep L
        { L with
          totalOut := L.totalOut + (out + fee)
          unassignedCoins := pre ++ post
          escrowTotal := L.escrowTotal + out }
  /-- B2: applied `0x51` data reveal or revoke consuming one unassigned
      data reserve (`DATA_RESERVE`). -/
  | dataConsume (L : BranchLedger) (hpos : 0 < L.unassignedDataCount) :
      SoundStep L
        { L with
          totalOut := L.totalOut + Pins.dataReserve
          unassignedDataCount := L.unassignedDataCount - 1 }

/-- B0b preservation for coin deposits. -/
theorem b0b_coin_deposit_preserves {L : BranchLedger} (v : Nat)
    (h : SharedHiddenBalance L) :
    SharedHiddenBalance { L with totalIn := L.totalIn + v, unassignedCoins := v :: L.unassignedCoins } := by
  obtain ⟨hle, heq⟩ := h
  simp only [SharedHiddenBalance, listSum]
  omega

/-- B0b preservation for data deposits. -/
theorem b0b_data_deposit_preserves {L : BranchLedger}
    (h : SharedHiddenBalance L) :
    SharedHiddenBalance
      { L with totalIn := L.totalIn + Pins.dataReserve, unassignedDataCount := L.unassignedDataCount + 1 } := by
  obtain ⟨hle, heq⟩ := h
  simp only [SharedHiddenBalance, Nat.mul_succ]
  omega

/-- B0b preservation for escrow recommits. -/
theorem b0b_escrow_recommit_preserves {L : BranchLedger} (r : Nat)
    (h : SharedHiddenBalance L) :
    SharedHiddenBalance
      { L with
        totalIn := L.totalIn + r
        unassignedCoins := r :: L.unassignedCoins
        escrowTotal := L.escrowTotal - r } := by
  obtain ⟨hle, heq⟩ := h
  simp only [SharedHiddenBalance, listSum]
  omega

/-- B1 preservation for applied ordinary coin spends (`v = out + rem + fee`). -/
theorem b1_ordinary_spend_preserves {L : BranchLedger} {pre post : List Nat}
    {v out rem fee : Nat}
    (h : SharedHiddenBalance L)
    (hmem : L.unassignedCoins = pre ++ v :: post)
    (hcons : v = out + rem + fee) :
    SharedHiddenBalance
      { L with totalOut := L.totalOut + (out + fee), unassignedCoins := pre ++ rem :: post } := by
  obtain ⟨hle, heq⟩ := h
  rw [hmem, listSum_append] at heq
  simp only [listSum] at heq
  simp only [SharedHiddenBalance, listSum_append, listSum]
  omega

/-- B1 preservation for applied policy reveals (`v = out + fee`, zero remainder). -/
theorem b1_policy_reveal_preserves {L : BranchLedger} {pre post : List Nat}
    {v out fee : Nat}
    (h : SharedHiddenBalance L)
    (hmem : L.unassignedCoins = pre ++ v :: post)
    (hcons : v = out + fee) :
    SharedHiddenBalance
      { L with
        totalOut := L.totalOut + (out + fee)
        unassignedCoins := pre ++ post
        escrowTotal := L.escrowTotal + out } := by
  obtain ⟨hle, heq⟩ := h
  rw [hmem, listSum_append] at heq
  simp only [listSum] at heq
  simp only [SharedHiddenBalance, listSum_append]
  omega

/-- B2 preservation for applied `0x51` data reveals and revokes. -/
theorem b2_data_consume_preserves {L : BranchLedger}
    (h : SharedHiddenBalance L) (hpos : 0 < L.unassignedDataCount) :
    SharedHiddenBalance
      { L with
        totalOut := L.totalOut + Pins.dataReserve
        unassignedDataCount := L.unassignedDataCount - 1 } := by
  obtain ⟨hle, heq⟩ := h
  have hsplit : Pins.dataReserve * L.unassignedDataCount =
      Pins.dataReserve * (L.unassignedDataCount - 1) + Pins.dataReserve := by
    cases hcnt : L.unassignedDataCount with
    | zero => omega
    | succ k => simp [Nat.mul_succ]
  rw [hsplit] at heq
  simp only [SharedHiddenBalance]
  omega

/-- B3 single-step preservation combining B0b, B1, and B2. -/
theorem b3_shared_hidden_balance_step {L L' : BranchLedger}
    (h : SharedHiddenBalance L) (hstep : SoundStep L L') :
    SharedHiddenBalance L' := by
  cases hstep with
  | coinDeposit v => exact b0b_coin_deposit_preserves v h
  | dataDeposit => exact b0b_data_deposit_preserves h
  | escrowRecommit r _ => exact b0b_escrow_recommit_preserves r h
  | ordinaryCoinSpend _ _ _ _ _ _ hmem hcons => exact b1_ordinary_spend_preserves h hmem hcons
  | policyReveal _ _ _ _ _ hmem hcons => exact b1_policy_reveal_preserves h hmem hcons
  | dataConsume hpos => exact b2_data_consume_preserves h hpos

/-- Multi-step sound branch trace of length `T`. -/
inductive SoundTrace : Nat → BranchLedger → BranchLedger → Prop where
  | nil (L : BranchLedger) : SoundTrace 0 L L
  | cons {T : Nat} {L0 L1 L2 : BranchLedger} :
      SoundStep L0 L1 → SoundTrace T L1 L2 → SoundTrace (T + 1) L0 L2

/-- B3 deterministic composition over any `T`-transaction sound branch:
    starting from a reconciled checkpoint (including genesis), the shared
    hidden balance equation holds after all `T` transactions. -/
theorem b3_shared_hidden_balance_trace {T : Nat} {L0 LT : BranchLedger}
    (hinit : SharedHiddenBalance L0) (htrace : SoundTrace T L0 LT) :
    SharedHiddenBalance LT := by
  induction htrace with
  | nil _ => exact hinit
  | cons hstep _ ih => exact ih (b3_shared_hidden_balance_step hinit hstep)

/-! ### B0a–B3 Whole-Branch Concrete Security Bound & R2 Bundle Cutoff -/

/-- B0a per-step Merkle history/occupancy bound (`33 * keccakColl`). -/
def b0aStepBound (A : CryptoAssumptions) : Adv :=
  Adv.scale 33 A.keccakColl

/-- Per-transaction standalone backing failure bound:
    `starkExtract + 34 * keccakColl` = S1/B0a (`starkExtract + 33 * keccakColl`)
    plus S2/B0b outer-commitment/marker uniqueness (`1 * keccakColl`). -/
def b3StepBound (A : CryptoAssumptions) : Adv :=
  A.starkExtract + Adv.scale 34 A.keccakColl

/-- Whole-branch B3 bound over `T` standalone transactions (zero unverified
    recursive bundles): `T * (starkExtract + 34 * keccakColl)`. -/
def b3BranchBound (A : CryptoAssumptions) (T : Nat) : Adv :=
  Adv.scale T (b3StepBound A)

/-- Single standalone step backing experiment combining B0a (32-level Merkle
    path + empty leaf), extraction, and B0b/S2 commitment/marker binding. -/
structure B3StepExp (A : CryptoAssumptions) where
  stepFailProb : Adv
  extractFailProb : Adv
  b0aAttack : MerklePathAttack A Pins.coinTreeDepth
  outerBindCollProb : Adv
  decompose : stepFailProb ≤ extractFailProb + b0aAttack.nonOccupiedProb + outerBindCollProb
  extractBound : extractFailProb ≤ A.starkExtract
  outerBindBound : outerBindCollProb ≤ A.keccakColl

theorem b3_step_security (A : CryptoAssumptions) (exp : B3StepExp A) :
    exp.stepFailProb ≤ b3StepBound A := by
  have hpath := merklePathBinding_32 A exp.b0aAttack
  have h34 : Adv.eqv (Adv.scale 33 A.keccakColl + A.keccakColl) (Adv.scale 34 A.keccakColl) :=
    Adv.eqv_symm (Adv.scale_succ_eqv 33 A.keccakColl)
  have h1 : exp.extractFailProb + exp.b0aAttack.nonOccupiedProb + exp.outerBindCollProb ≤
      A.starkExtract + Adv.scale 33 A.keccakColl + A.keccakColl :=
    Adv.add_le_add (Adv.add_le_add exp.extractBound hpath) exp.outerBindBound
  have h2 : A.starkExtract + Adv.scale 33 A.keccakColl + A.keccakColl ≤ b3StepBound A := by
    refine Adv.le_trans (Adv.le_of_eqv (Adv.add_assoc_eqv _ _ _)) ?_
    exact Adv.add_le_add_left A.starkExtract (Adv.le_of_eqv h34)
  exact Adv.le_trans (Adv.le_trans exp.decompose h1) h2

/-- Whole-branch B3 experiment over `T` standalone transactions (no applied
    recursive bundles). -/
structure B3BranchExp (A : CryptoAssumptions) (T : Nat) where
  balanceViolationProb : Adv
  stepProbs : List Adv
  stepCount : stepProbs.length = T
  unionCover : balanceViolationProb ≤ Adv.sum stepProbs
  stepBounds : ∀ p ∈ stepProbs, p ≤ b3StepBound A

/-- B3 (Whole-Branch Shared Hidden Balance): across any `T`-transaction branch
    without unverified recursive bundles, `SharedHiddenBalance` fails with
    probability at most `T * (starkExtract + 34 * keccakColl)`. -/
theorem b3_whole_branch_security (A : CryptoAssumptions) (T : Nat)
    (exp : B3BranchExp A T) :
    exp.balanceViolationProb ≤ b3BranchBound A T := by
  have hu := Adv.unionBound_uniform exp.unionCover exp.stepBounds
  rw [exp.stepCount] at hu
  exact hu

/-- Whole-branch B3 bound when `B` applied recursive private bundles are also
    present (R2 cutoff): requires `B * (recExtract + poseidon2Coll)` in
    addition to the `T`-transaction standalone bound. -/
def b3WithBundlesBound (A : CryptoAssumptions) (T B : Nat) : Adv :=
  b3BranchBound A T + Adv.scale B (A.recExtract + A.poseidon2Coll)

/-- Whole-branch B3 experiment crossing `B` applied recursive bundles (R2). -/
structure B3WithBundlesExp (A : CryptoAssumptions) (T B : Nat) where
  balanceViolationProb : Adv
  standaloneExp : B3BranchExp A T
  bundleProbs : List Adv
  bundleCount : bundleProbs.length = B
  decompose : balanceViolationProb ≤ standaloneExp.balanceViolationProb + Adv.sum bundleProbs
  bundleBounds : ∀ p ∈ bundleProbs, p ≤ A.recExtract + A.poseidon2Coll

/-- B3 with R2 Recursive Bundles: crossing `B` applied private bundles adds
    `B * (recExtract + poseidon2Coll)`. -/
theorem b3_with_bundles_security (A : CryptoAssumptions) (T B : Nat)
    (exp : B3WithBundlesExp A T B) :
    exp.balanceViolationProb ≤ b3WithBundlesBound A T B := by
  have hst := b3_whole_branch_security A T exp.standaloneExp
  have hbun := Adv.unionBound_uniform (Adv.le_refl (Adv.sum exp.bundleProbs)) exp.bundleBounds
  rw [exp.bundleCount] at hbun
  exact Adv.le_trans exp.decompose (Adv.add_le_add hst hbun)

/-- Explicit R2 bundle cutoff: whenever `B ≥ 1` applied bundles appear and
    assumptions are positive, `b3WithBundlesBound` strictly exceeds the
    standalone `b3BranchBound` (cannot claim B3 across unverified bundles
    without `recExtract + poseidon2Coll`). -/
theorem b3_bundle_cutoff_requires_recExtract (A : CryptoAssumptions)
    (hpos : AllPositive A) (T : Nat) {B : Nat} (hB : 1 ≤ B) :
    ¬ (b3WithBundlesBound A T B ≤ b3BranchBound A T) := by
  apply Adv.not_le_of_lt
  have hrec : Adv.zero < A.recExtract + A.poseidon2Coll :=
    Adv.lt_of_lt_of_le hpos.recExtractPos (Adv.le_add_right _ _)
  have hbunPos : Adv.zero < Adv.scale B (A.recExtract + A.poseidon2Coll) :=
    Adv.scale_pos (by omega) hrec
  exact Adv.lt_add_of_pos_right _ _ hbunPos

/-! ### Z1 & Z2: Whole-Branch Authorization -/

/-- Z1 whole-branch adaptive unauthorized coin-spend bound across `T` steps
    (for up to `T` fresh targets): `T * (starkSimExt + sha3Prf + keccakPre + keccakColl)`. -/
def z1BranchBound (A : CryptoAssumptions) (T : Nat) : Adv :=
  Adv.scale T (Coin.s3Bound A)

/-- Tighter Z1 single-target whole-branch bound across `T` adaptive attempts:
    `T * (starkSimExt + keccakColl) + sha3Prf + keccakPre`. -/
def z1SingleTargetBound (A : CryptoAssumptions) (T : Nat) : Adv :=
  Adv.scale T (A.starkSimExt + A.keccakColl) + A.sha3Prf + A.keccakPre

structure Z1BranchExp (A : CryptoAssumptions) (T : Nat) where
  branchCoinForgeProb : Adv
  attemptProbs : List Adv
  attemptCount : attemptProbs.length = T
  unionCover : branchCoinForgeProb ≤ Adv.sum attemptProbs
  attemptBounds : ∀ p ∈ attemptProbs, p ≤ Coin.s3Bound A

/-- Z1 (Whole-Branch Authorization of Applied Coin Spends): adaptive forgery
    across `T` steps succeeds with probability `≤ T * (starkSimExt + sha3Prf + keccakPre + keccakColl)`. -/
theorem z1_whole_branch_coin_auth (A : CryptoAssumptions) (T : Nat)
    (exp : Z1BranchExp A T) :
    exp.branchCoinForgeProb ≤ z1BranchBound A T := by
  have hu := Adv.unionBound_uniform exp.unionCover exp.attemptBounds
  rw [exp.attemptCount] at hu
  exact hu

/-- Single-target Z1 experiment across `T` adaptive extraction/collision
    attempts against one fixed uncorrupted target key. -/
structure Z1SingleTargetExp (A : CryptoAssumptions) (T : Nat) where
  branchCoinForgeProb : Adv
  attemptProbs : List Adv
  attemptCount : attemptProbs.length = T
  targetPrfProb : Adv
  targetPreProb : Adv
  unionCover : branchCoinForgeProb ≤ Adv.sum attemptProbs + targetPrfProb + targetPreProb
  attemptBounds : ∀ p ∈ attemptProbs, p ≤ A.starkSimExt + A.keccakColl
  prfBound : targetPrfProb ≤ A.sha3Prf
  preBound : targetPreProb ≤ A.keccakPre

/-- Single-target Z1 bound: `T * (starkSimExt + keccakColl) + sha3Prf + keccakPre`. -/
theorem z1_single_target_coin_auth (A : CryptoAssumptions) (T : Nat)
    (exp : Z1SingleTargetExp A T) :
    exp.branchCoinForgeProb ≤ z1SingleTargetBound A T := by
  have hu := Adv.unionBound_uniform (Adv.le_refl (Adv.sum exp.attemptProbs)) exp.attemptBounds
  rw [exp.attemptCount] at hu
  exact Adv.le_trans exp.unionCover
    (Adv.add_le_add (Adv.add_le_add hu exp.prfBound) exp.preBound)

/-- Z2 whole-branch adaptive unauthorized data reveal/revoke bound across `T`
    steps (two-win experiment covering both reveal and revoke purposes):
    `T * (starkSimExt + sha3Prf + keccakPre + keccakColl)`. -/
def z2BranchBound (A : CryptoAssumptions) (T : Nat) : Adv :=
  Adv.scale T (A.starkSimExt + A.sha3Prf + A.keccakPre + A.keccakColl)

structure Z2BranchExp (A : CryptoAssumptions) (T : Nat) where
  branchDataForgeProb : Adv
  revealWinProbs : List Adv
  revokeWinProbs : List Adv
  stepCount : revealWinProbs.length + revokeWinProbs.length = T
  unionCover : branchDataForgeProb ≤ Adv.sum revealWinProbs + Adv.sum revokeWinProbs
  revealBounds : ∀ p ∈ revealWinProbs, p ≤ A.starkSimExt + A.sha3Prf + A.keccakPre + A.keccakColl
  revokeBounds : ∀ p ∈ revokeWinProbs, p ≤ A.starkSimExt + A.sha3Prf + A.keccakPre + A.keccakColl

/-- Z2 (Whole-Branch Authorization of Data Reveal and Revoke): in the two-win
    experiment across `T` adaptive attempts, an unauthorized reveal or revoke
    succeeds with probability `≤ T * (starkSimExt + sha3Prf + keccakPre + keccakColl)`. -/
theorem z2_whole_branch_data_auth (A : CryptoAssumptions) (T : Nat)
    (exp : Z2BranchExp A T) :
    exp.branchDataForgeProb ≤ z2BranchBound A T := by
  let stepB := A.starkSimExt + A.sha3Prf + A.keccakPre + A.keccakColl
  have h1 := Adv.unionBound_uniform (Adv.le_refl (Adv.sum exp.revealWinProbs)) exp.revealBounds
  have h2 := Adv.unionBound_uniform (Adv.le_refl (Adv.sum exp.revokeWinProbs)) exp.revokeBounds
  have hsum : Adv.sum exp.revealWinProbs + Adv.sum exp.revokeWinProbs ≤
      Adv.scale exp.revealWinProbs.length stepB + Adv.scale exp.revokeWinProbs.length stepB :=
    Adv.add_le_add h1 h2
  have hcomb : Adv.eqv
      (Adv.scale exp.revealWinProbs.length stepB + Adv.scale exp.revokeWinProbs.length stepB)
      (Adv.scale (exp.revealWinProbs.length + exp.revokeWinProbs.length) stepB) :=
    Adv.eqv_symm (Adv.scale_add_eqv _ _ stepB)
  have htot := Adv.le_trans (Adv.le_trans exp.unionCover hsum) (Adv.le_of_eqv hcomb)
  rw [exp.stepCount] at htot
  exact htot

/-! ### R1–R4: Recursive Roots & Registered-Account Authorization -/

/-- Poseidon2 running digest over an ordered list of root items (snoc/foldl). -/
def foldDigest (absorb : Nat → Nat → Nat) (init : Nat) : List Nat → Nat
  | [] => init
  | x :: xs => foldDigest absorb (absorb init x) xs

private theorem foldDigest_append (absorb : Nat → Nat → Nat) (init : Nat)
    (xs ys : List Nat) :
    foldDigest absorb init (xs ++ ys) = foldDigest absorb (foldDigest absorb init xs) ys := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => exact ih (absorb init x)

/-- Constructive R1 ordered-list binding: two distinct equal-length item lists
    that yield the same Poseidon2 running digest constructively exhibit a
    Poseidon2 compression collision. -/
def r1_ordered_list_collision (absorb : Nat → Nat → Nat) (init : Nat) :
    ∀ (xs ys : List Nat),
      xs.length = ys.length →
      xs ≠ ys →
      foldDigest absorb init xs = foldDigest absorb init ys →
      HashCollision (fun p : Nat × Nat => absorb p.1 p.2)
  | [], [], _, hne, _ => absurd rfl hne
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, hne, hdig => by
    -- Peel from the right by reversing or inspect head via induction on length.
    -- Use snoc decomposition cleanly via `List.reverse` on `xs` and `ys`:
    exact
      let rec go : ∀ (n : Nat) (a b : List Nat),
          a.length = n → b.length = n → a ≠ b →
          foldDigest absorb init a = foldDigest absorb init b →
          HashCollision (fun p : Nat × Nat => absorb p.1 p.2)
        | 0, [], [], _, _, hne', _ => absurd rfl hne'
        | 0, _ :: _, _, ha, _, _, _ => by simp at ha
        | 0, _, _ :: _, _, hb, _, _ => by simp at hb
        | k + 1, a, b, ha, hb, hne', hdig' =>
          match hpa : a.reverse, hpb : b.reverse with
          | [], _ => by
            have := congrArg List.length hpa
            simp [ha] at this
          | _, [] => by
            have := congrArg List.length hpb
            simp [hb] at this
          | ax :: ar, bx :: br =>
            have ha_eq : a = ar.reverse ++ [ax] := by
              have := congrArg List.reverse hpa
              simpa [List.reverse_reverse] using this
            have hb_eq : b = br.reverse ++ [bx] := by
              have := congrArg List.reverse hpb
              simpa [List.reverse_reverse] using this
            have hda : foldDigest absorb init a = absorb (foldDigest absorb init ar.reverse) ax := by
              rw [ha_eq, foldDigest_append]; rfl
            have hdb : foldDigest absorb init b = absorb (foldDigest absorb init br.reverse) bx := by
              rw [hb_eq, foldDigest_append]; rfl
            have hlast : absorb (foldDigest absorb init ar.reverse) ax =
                absorb (foldDigest absorb init br.reverse) bx := by
              rw [← hda, ← hdb]; exact hdig'
            if hstate : (foldDigest absorb init ar.reverse, ax) = (foldDigest absorb init br.reverse, bx) then
              have hax : ax = bx := congrArg Prod.snd hstate
              have hprev : foldDigest absorb init ar.reverse = foldDigest absorb init br.reverse :=
                congrArg Prod.fst hstate
              have har_len : ar.reverse.length = k := by
                have h1 := congrArg List.length ha_eq
                rw [ha, List.length_append, List.length_singleton] at h1
                omega
              have hbr_len : br.reverse.length = k := by
                have h1 := congrArg List.length hb_eq
                rw [hb, List.length_append, List.length_singleton] at h1
                omega
              have hprev_ne : ar.reverse ≠ br.reverse := by
                intro heq
                apply hne'
                rw [ha_eq, hb_eq, heq, hax]
              go k ar.reverse br.reverse har_len hbr_len hprev_ne hprev
            else
              ⟨(foldDigest absorb init ar.reverse, ax),
               (foldDigest absorb init br.reverse, bx),
               hstate, hlast⟩
      go (xs.length + 1) (x :: xs) (y :: ys) rfl (by simpa using hlen.symm) hne hdig

/-- Exact concrete bound for R1 (Ordered Root Inputs): `recExtract + poseidon2Coll`. -/
def r1Bound (A : CryptoAssumptions) : Adv :=
  A.recExtract + A.poseidon2Coll

structure R1Experiment (A : CryptoAssumptions) where
  reorderOrAlterProb : Adv
  recExtractFailProb : Adv
  poseidon2CollProb : Adv
  decompose : reorderOrAlterProb ≤ recExtractFailProb + poseidon2CollProb
  recExtractBound : recExtractFailProb ≤ A.recExtract
  poseidon2CollBound : poseidon2CollProb ≤ A.poseidon2Coll

/-- R1 (Ordered Root Inputs): accepted production shrink binds the ordered
    active item list except with probability `≤ recExtract + poseidon2Coll`. -/
theorem r1_ordered_root_inputs (A : CryptoAssumptions) (exp : R1Experiment A) :
    exp.reorderOrAlterProb ≤ r1Bound A :=
  Adv.le_trans exp.decompose (Adv.add_le_add exp.recExtractBound exp.poseidon2CollBound)

/-- Exact concrete bound for R2 (Private Bundle Backing over `k` active
    children): `recExtract + poseidon2Coll + k * (34 * keccakColl)`. -/
def r2Bound (A : CryptoAssumptions) (k : Nat) : Adv :=
  A.recExtract + A.poseidon2Coll + Adv.scale k (Adv.scale 34 A.keccakColl)

structure R2Experiment (A : CryptoAssumptions) (k : Nat) where
  bundleFailProb : Adv
  r1Exp : R1Experiment A
  childCollProbs : List Adv
  childCount : childCollProbs.length = k
  decompose : bundleFailProb ≤ r1Exp.reorderOrAlterProb + Adv.sum childCollProbs
  childBounds : ∀ p ∈ childCollProbs, p ≤ Adv.scale 34 A.keccakColl

/-- R2 (Private Bundle Backing): backing `k` active reveals inside a private
    bundle depends explicitly on `recExtract + poseidon2Coll` plus per-child
    Merkle/commitment binding `k * (34 * keccakColl)`. -/
theorem r2_private_bundle_backing (A : CryptoAssumptions) (k : Nat)
    (exp : R2Experiment A k) :
    exp.bundleFailProb ≤ r2Bound A k := by
  have hr1 := r1_ordered_root_inputs A exp.r1Exp
  have hch := Adv.unionBound_uniform (Adv.le_refl (Adv.sum exp.childCollProbs)) exp.childBounds
  rw [exp.childCount] at hch
  exact Adv.le_trans exp.decompose (Adv.add_le_add hr1 hch)

/-- Exact concrete bound for R3 (Public-Root ML-DSA Signature Authenticity):
    `recExtract + mldsaEuf + keccakColl`. -/
def r3Bound (A : CryptoAssumptions) : Adv :=
  A.recExtract + A.mldsaEuf + A.keccakColl

structure R3Experiment (A : CryptoAssumptions) where
  forgeSigProb : Adv
  recExtractFailProb : Adv
  mldsaForgeProb : Adv
  keyIdOrTxHashCollProb : Adv
  decompose : forgeSigProb ≤ recExtractFailProb + mldsaForgeProb + keyIdOrTxHashCollProb
  recExtractBound : recExtractFailProb ≤ A.recExtract
  mldsaBound : mldsaForgeProb ≤ A.mldsaEuf
  collBound : keyIdOrTxHashCollProb ≤ A.keccakColl

/-- R3 (Public-Root ML-DSA Signature Authenticity): forging an active `0x56`
    public-root ML-DSA-44 signature under `ghost/tx/v1` succeeds with
    probability `≤ recExtract + mldsaEuf + keccakColl`. -/
theorem r3_public_root_signatures (A : CryptoAssumptions) (exp : R3Experiment A) :
    exp.forgeSigProb ≤ r3Bound A :=
  Adv.le_trans exp.decompose
    (Adv.add_le_add (Adv.add_le_add exp.recExtractBound exp.mldsaBound) exp.collBound)

/-! ### R4: Registered-Account Authorization (Key Hash `tr`, Scheme, Rescue Sunset) -/

/-- Whether rescue scheme `0x0003` (hybrid ML-DSA half) is still active at
    `blockHeight` under optional `sunsetHeight`. -/
def rescueLive (sunsetHeight : Option Nat) (blockHeight : Nat) : Bool :=
  match sunsetHeight with
  | none => true
  | some h => decide (blockHeight < h)

/-- R4 registered-account authorization check for a `0x57` public-root binding:
    1. Nonzero registered key hash tagged with `GhostMLDSAKeyHashTag` (`regKeyHash ≠ 0`).
    2. Exact correspondence between registered key hash and the public-root
       circuit's 32-byte `SHAKE256(vk)[0..32]` identity `tr` (`regKeyHash = circuitTr`).
    3. Exact scheme match between binding transaction and registry (`declaredScheme = recordedScheme`).
    4. Permitted ML-DSA scheme (`0x0001`, or `0x0003` strictly before rescue sunset). -/
structure R4AccountCheck where
  keyHashTag : String
  regKeyHash : Nat
  circuitTr : Nat
  recordedScheme : Nat
  declaredScheme : Nat
  sunsetHeight : Option Nat
  blockHeight : Nat
deriving DecidableEq, Repr

def r4Authorized (c : R4AccountCheck) : Bool :=
  decide (c.keyHashTag = Pins.tagMldsaKeyHash) &&
  decide (c.regKeyHash ≠ 0) &&
  decide (c.regKeyHash = c.circuitTr) &&
  decide (c.declaredScheme = c.recordedScheme) &&
  (decide (c.recordedScheme = Pins.schemeMldsa44) ||
   (decide (c.recordedScheme = Pins.schemeHybridMl) && rescueLive c.sunsetHeight c.blockHeight))

/-- Exact characterization of R4 registered-account authorization. -/
theorem r4_authorization_exact (c : R4AccountCheck) :
    r4Authorized c = true ↔
      c.keyHashTag = Pins.tagMldsaKeyHash ∧
      c.regKeyHash ≠ 0 ∧
      c.regKeyHash = c.circuitTr ∧
      c.declaredScheme = c.recordedScheme ∧
      (c.recordedScheme = Pins.schemeMldsa44 ∨
       (c.recordedScheme = Pins.schemeHybridMl ∧ rescueLive c.sunsetHeight c.blockHeight = true)) := by
  simp only [r4Authorized, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨htag, hnz⟩, htr⟩, hsch⟩, hmode⟩
    exact ⟨htag, hnz, htr, hsch, hmode⟩
  · rintro ⟨htag, hnz, htr, hsch, hmode⟩
    exact ⟨⟨⟨⟨htag, hnz⟩, htr⟩, hsch⟩, hmode⟩

/-- Rescue sunset enforcement: at or above `sunsetHeight`, hybrid ML-DSA scheme
    `0x0003` is deterministically rejected by R4 (`r4Authorized c = false`). -/
theorem r4_sunset_blocks_hybrid_ml (c : R4AccountCheck) (s : Nat)
    (hsunset : c.sunsetHeight = some s)
    (hafter : s ≤ c.blockHeight)
    (hhybrid : c.recordedScheme = Pins.schemeHybridMl) :
    r4Authorized c = false := by
  by_cases h : r4Authorized c = true
  · have hmode := (r4_authorization_exact c).mp h |>.2.2.2.2
    rcases hmode with h1 | ⟨_, hlive⟩
    · rw [hhybrid] at h1
      simp [Pins.schemeHybridMl, Pins.schemeMldsa44] at h1
    · rw [hsunset] at hlive
      simp only [rescueLive, decide_eq_true_eq] at hlive
      omega
  · cases hval : r4Authorized c
    · rfl
    · exact absurd hval h

/-- R4 concrete security experiment combining R4 registered-account checks with
    R3 public-root ML-DSA signature authenticity. -/
structure R4Experiment (A : CryptoAssumptions) where
  check : R4AccountCheck
  checkPasses : r4Authorized check = true
  forgeAccountTxProb : Adv
  r3Exp : R3Experiment A
  reducesToR3 : forgeAccountTxProb ≤ r3Exp.forgeSigProb

/-- R4 (Registered-Account Authorization): once `GhostMLDSAKeyHashTag` /
    SHAKE256 `tr` match, scheme match, and rescue-sunset checks pass, forging
    an unauthorized `0x57` binding transaction succeeds with probability
    `≤ recExtract + mldsaEuf + keccakColl`. -/
theorem r4_registered_account_auth (A : CryptoAssumptions) (exp : R4Experiment A) :
    exp.forgeAccountTxProb ≤ r3Bound A :=
  Adv.le_trans exp.reducesToR3 (r3_public_root_signatures A exp.r3Exp)

/-- SLH-DSA rescue authorization (`0x0002` or `0x0004` via direct `0x52`):
    never disabled by rescue sunset; bounded by `slhdsaEuf + keccakColl`. -/
def slhRescueBound (A : CryptoAssumptions) : Adv :=
  A.slhdsaEuf + A.keccakColl

structure R4SlhRescueExp (A : CryptoAssumptions) where
  scheme : Nat
  isSlhScheme : scheme = Pins.schemeSlhdsa128s ∨ scheme = Pins.schemeHybridSlh
  forgeRescueProb : Adv
  slhForgeProb : Adv
  txHashCollProb : Adv
  decompose : forgeRescueProb ≤ slhForgeProb + txHashCollProb
  slhBound : slhForgeProb ≤ A.slhdsaEuf
  collBound : txHashCollProb ≤ A.keccakColl

theorem r4_slh_rescue_auth (A : CryptoAssumptions) (exp : R4SlhRescueExp A) :
    exp.forgeRescueProb ≤ slhRescueBound A :=
  Adv.le_trans exp.decompose (Adv.add_le_add exp.slhBound exp.collBound)

end Ghost.Security.Branch

#print axioms Ghost.Security.Branch.b3_genesis_balanced
#print axioms Ghost.Security.Branch.b0b_coin_deposit_preserves
#print axioms Ghost.Security.Branch.b0b_data_deposit_preserves
#print axioms Ghost.Security.Branch.b0b_escrow_recommit_preserves
#print axioms Ghost.Security.Branch.b1_ordinary_spend_preserves
#print axioms Ghost.Security.Branch.b1_policy_reveal_preserves
#print axioms Ghost.Security.Branch.b2_data_consume_preserves
#print axioms Ghost.Security.Branch.b3_shared_hidden_balance_step
#print axioms Ghost.Security.Branch.b3_shared_hidden_balance_trace
#print axioms Ghost.Security.Branch.b3_step_security
#print axioms Ghost.Security.Branch.b3_whole_branch_security
#print axioms Ghost.Security.Branch.b3_with_bundles_security
#print axioms Ghost.Security.Branch.b3_bundle_cutoff_requires_recExtract
#print axioms Ghost.Security.Branch.z1_whole_branch_coin_auth
#print axioms Ghost.Security.Branch.z1_single_target_coin_auth
#print axioms Ghost.Security.Branch.z2_whole_branch_data_auth
#print axioms Ghost.Security.Branch.r1_ordered_list_collision
#print axioms Ghost.Security.Branch.r1_ordered_root_inputs
#print axioms Ghost.Security.Branch.r2_private_bundle_backing
#print axioms Ghost.Security.Branch.r3_public_root_signatures
#print axioms Ghost.Security.Branch.r4_authorization_exact
#print axioms Ghost.Security.Branch.r4_sunset_blocks_hybrid_ml
#print axioms Ghost.Security.Branch.r4_registered_account_auth
#print axioms Ghost.Security.Branch.r4_slh_rescue_auth
