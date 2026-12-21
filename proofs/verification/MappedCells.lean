import AmountProfiles
import Conservation

namespace Ghost.Variants

def Placed (l : Layout) : Prop :=
  3824 ≤ l.width ∧ l.inputAt < 2048 ∧ l.changeAt < 2048 ∧
  l.payout + 32 = l.fee ∧ l.fee + 32 ≤ l.publicSize

theorem positions : Placed ordinary ∧ Placed legacy ∧ Placed policy ∧ Placed scale := by
  unfold Placed
  decide

/-- The arithmetic rows have been checked against the evaluator for each
statement. A policy uses its own six equations and an extra zero gate. -/
structure Projected (l : Layout) (p : Word) (t : Trace) : Prop where
  bytes : ∀ i < l.publicSize, p i < 256
  canonical : ∀ r < 2048, ∀ c < l.width, t r c < modulus
  input : PrivateRow t l.inputAt 3802
  rest : PrivateRow t l.changeAt 3808
  stable : ∀ r < 2047, ∀ c, 3802 ≤ c → c < 3814 → t (r + 1) c = t r c
  outHigh : ∀ i < 20, p (l.payout + i) = 0
  feeHigh : ∀ i < 20, p (l.fee + i) = 0
  carryBits : ∀ i < 10, bit (t 0 (3814 + i))
  exclusive : ∀ i < 5, (t 0 (3814 + 2 * i) * t 0 (3815 + 2 * i)) % modulus = 0
  rows : if l.empty then PolicyRows p (t 0) else Equations p (t 0)
  zero : l.empty = true → ∀ i < 6, t 0 (3808 + i) = 0

-- Map just the cells used in the arithmetic proof. Other columns and
-- public fields are padded, without asserting anything about their values.
def source (l : Layout) (r : Nat) : Nat :=
  if r = 120 then l.inputAt else if r = 984 then l.changeAt else r

def grid (l : Layout) (t : Trace) : Trace :=
  fun r c => if c < 3824 then t (source l r) c else 0

def view (l : Layout) (p : Word) : Word :=
  fun i => if 163 ≤ i ∧ i < 227 then p (l.payout + (i - 163)) else 0

variable {l : Layout} {p : Word} {t : Trace}

theorem sourceBound (good : Placed l) {r : Nat} (hr : r < 2048) :
    source l r < 2048 := by
  unfold source
  unfold Placed at good
  split <;> try split
  all_goals omega

theorem canonical (h : Projected l p t) (good : Placed l) :
    ∀ r < 2048, ∀ c < 3890, grid l t r c < modulus := by
  intro r hr c _
  unfold grid
  split
  · exact h.canonical _ (sourceBound good hr) _ (by have := good.1; omega)
  · decide

theorem byteBound (h : Projected l p t) (good : Placed l) :
    ∀ i < 655, view l p i < 256 := by
  intro i _
  unfold view
  split
  · unfold Placed at good
    exact h.bytes _ (by omega)
  · decide

theorem sameLimb (h : Projected l p t) {r c : Nat} (hr : r < 2048)
    (lo : 3802 ≤ c) (hi : c < 3814) : t r c = t 0 c := by
  induction r with
  | zero => rfl
  | succ r ih => exact (h.stable r (by omega) c lo hi).trans (ih (by omega))

theorem constant (h : Projected l p t) (good : Placed l) :
    ∀ r < 2047, ∀ c, 3802 ≤ c → c < 3814 → grid l t (r+1) c = grid l t r c := by
  intro r hr c lo hi
  have hc : c < 3824 := by omega
  simp only [grid, if_pos hc]
  rw [sameLimb h (sourceBound good (by omega)) lo hi, sameLimb h (sourceBound good (by omega)) lo hi]

end Ghost.Variants

#print axioms Ghost.Variants.positions
#print axioms Ghost.Variants.sourceBound
#print axioms Ghost.Variants.canonical
#print axioms Ghost.Variants.byteBound
#print axioms Ghost.Variants.sameLimb
#print axioms Ghost.Variants.constant
