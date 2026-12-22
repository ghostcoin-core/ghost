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

end Ghost.Meter

#print axioms Ghost.Meter.acceptedPrefix
