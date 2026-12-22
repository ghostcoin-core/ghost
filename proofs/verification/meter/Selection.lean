import Refunds

namespace Ghost.Meter

-- Original signed gas limit and measured execution on a fixed history.
structure Payment where
  limit : Nat
  bill : AccountGas

def Payment.valid (p : Payment) : Prop :=
  p.bill.valid ∧ p.bill.gross ≤ p.limit

def Payment.paid (p : Payment) := p.bill.gross - p.bill.refund

-- Accumulate the extra allowance from each execution separately. The
-- amount from the receipt can include a refund for the return itself.
def Payment.cost (p : Payment) :=
  p.paid + p.bill.calls * shortfall +
    (p.bill.refund - credit p.bill.gross p.bill.refund p.bill.calls)

-- Each transaction must still fit its original upfront gas check.
def limitsFit : Nat → List Payment → Prop
  | _, [] => True
  | gas, p :: ps => p.bill.gross ≤ p.limit ∧ p.limit ≤ gas ∧ limitsFit (gas - p.paid) ps

def prefixCount : Nat → Nat → List Payment → Nat
  | _, _, [] => 0
  | gas, room, p :: ps =>
    if p.limit ≤ gas ∧ p.cost ≤ room then
      1 + prefixCount (gas - p.paid) (room - p.cost) ps
    else 0

-- An ordered prefix passes exactly when it ends at or before the
-- selector's stopping point. The independent block comparison adds
-- the gross reservations. It never pools refund credits across calls.
theorem acceptedPrefix {ps : List Payment} (ok : ∀ p ∈ ps, p.valid)
    (n gas room : Nat) :
    (n ≤ ps.length ∧ limitsFit gas (ps.take n) ∧
      ((ps.take n).map (fun p => p.bill.weight)).sum ≤ room) ↔
    n ≤ prefixCount gas room ps := by
  induction ps generalizing n gas room with
  | nil => simp [limitsFit, prefixCount]
  | cons p ps ih =>
    cases n with
    | zero => simp [limitsFit]
    | succ n =>
      obtain ⟨⟨charged, cap⟩, signed⟩ := ok p (by simp)
      have cost : p.bill.weight = p.cost := (reserveAfterRefund charged cap).1
      have rest := ih (fun q h => ok q (by simp [h]))
        n (gas - p.paid) (room - p.cost)
      simp only [List.length_cons, Nat.succ_le_succ_iff, List.take_succ_cons, limitsFit, List.map_cons, List.sum_cons,
        cost, prefixCount]
      split
      · rename_i fits
        constructor
        · rintro ⟨length, ⟨_, _, limits⟩, total⟩
          have counted := rest.mp ⟨length, limits, by omega⟩
          omega
        · intro counted
          obtain ⟨length, limits, total⟩ := rest.mpr (by omega)
          exact ⟨length, ⟨signed, fits.1, limits⟩, by omega⟩
      · constructor
        · rintro ⟨_, ⟨_, _, _⟩, _⟩
          omega
        · intro
          omega

-- At a fixed budget, can the entire history be admitted just by moving
-- block boundaries? The signature fixes each payment as a whole. This
-- checks fixed measurements only. A change in state, price or eligibility
-- can invalidate the inputs even if the signed bytes are identical.
def fitsIndividually (gas room : Nat) (ps : List Payment) : Bool :=
  ps.all fun p => decide (p.limit ≤ gas ∧ p.bill.weight ≤ room)

theorem canRegroup {ps : List Payment} (ok : ∀ p ∈ ps, p.valid) (gas room : Nat) :
    (∃ blocks : List (List Payment), blocks.flatten = ps ∧
      ∀ block ∈ blocks, block.length ≤ prefixCount gas room block) ↔
    fitsIndividually gas room ps = true := by
  simp only [fitsIndividually, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨blocks, rfl, accepted⟩ p hp
    obtain ⟨block, hblock, member⟩ := List.mem_flatten.mp hp
    have valid : ∀ q ∈ block, q.valid :=
      fun q hq => ok q (List.mem_flatten.mpr ⟨block, hblock, hq⟩)
    obtain ⟨length, limits, total⟩ :=
      (acceptedPrefix valid block.length gas room).mpr (accepted block hblock)
    rw [List.take_length] at limits total
    clear accepted hblock valid length
    induction block generalizing gas with
    | nil => contradiction
    | cons q qs ih =>
      simp only [limitsFit, List.map_cons, List.sum_cons] at limits total
      rcases List.mem_cons.mp member with rfl | tail
      · exact ⟨limits.2.1, Nat.le_trans (Nat.le_add_right _ _) total⟩
      · have rest := ih _ tail limits.2.2 (Nat.le_trans (Nat.le_add_left _ _) total)
        exact ⟨Nat.le_trans rest.1 (Nat.sub_le _ _), rest.2⟩
  · intro each
    refine ⟨ps.map (fun p => [p]), List.flatMap_singleton' ps, ?_⟩
    intro block hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    obtain ⟨limit, weight⟩ := each p hp
    obtain ⟨⟨charged, cap⟩, _⟩ := ok p hp
    have cost : p.bill.weight = p.cost := (reserveAfterRefund charged cap).1
    rw [cost] at weight
    rw [prefixCount, if_pos ⟨limit, weight⟩, prefixCount]
    exact Nat.le_refl 1

-- Keep the measured charge and payer refund. Vary only the uniform
-- amount set aside for each fully charged return, even below its usual
-- price. Using the other work directly avoids truncated subtractions.
def AccountGas.otherWork (b : AccountGas) :=
  b.gross - b.calls * recommit - credit b.gross b.refund b.calls

def AccountGas.reserveAt (b : AccountGas) (perCall : Nat) :=
  b.otherWork + perCall * b.calls

def AccountGas.maxUniform (b : AccountGas) (room : Nat) :=
  (room - b.otherWork) / b.calls

-- A proposed comparison amount need not be an empirical lower bound.
-- For a measured transaction with at least one return, every uniform
-- reservation covering it is incompatible exactly in these two cases.
-- If the other work already exceeds the block, even zero cannot fit.
theorem uniformReservation {b : AccountGas} (ok : b.valid) (positive : 0 < b.calls)
    (room reference : Nat) :
    b.reserveAt fullCharge = b.weight ∧
    ((∀ rate, reference ≤ rate → room < b.reserveAt rate) ↔
      room < b.otherWork ∨ b.maxUniform room < reference) := by
  constructor
  · have charged := ok.1
    have creditBound : credit b.gross b.refund b.calls ≤ b.gross - b.calls * recommit :=
      Nat.le_trans (Nat.min_le_right _ _) (Nat.div_le_self _ _)
    simp only [AccountGas.reserveAt, AccountGas.otherWork, AccountGas.weight,
      reserved, shortfall, fullCharge, recommit, Nat.mul_comm 260000] at *
    omega
  · have bound : reference ≤ b.maxUniform room ↔ reference * b.calls ≤ room - b.otherWork :=
      Nat.le_div_iff_mul_le positive
    unfold AccountGas.reserveAt
    constructor
    · intro excluded
      have first := excluded reference (Nat.le_refl _)
      omega
    · intro incompatible rate covers
      have more := Nat.mul_le_mul_right b.calls covers
      omega

end Ghost.Meter

#print axioms Ghost.Meter.acceptedPrefix
#print axioms Ghost.Meter.canRegroup
#print axioms Ghost.Meter.uniformReservation
