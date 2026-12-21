import Forward

namespace Ghost.Meter

/-- The Guard requests all remaining gas on each call. Ordinary
    instructions are represented by a base cost and zero native fee. -/
structure Bill where
  base : Nat
  fee : Nat
deriving DecidableEq, Repr

def need : List Bill → Nat
  | [] => 0
  | b :: tail => b.base + max (required b.fee) (b.fee + need tail)

def expense : List Bill → Nat
  | [] => 0
  | b :: tail => b.base + b.fee + expense tail

inductive Run : Nat → List Bill → Nat → Prop
  | stop {n} : Run n [] n
  | next {n b tail left} (base : b.base ≤ n)
      (child : b.fee ≤ cap (n-b.base))
      (rest : Run (n - (b.base + cap (n-b.base)) + (cap (n-b.base) - b.fee)) tail left) :
      Run n (b :: tail) left

variable {n left : Nat} {trace : List Bill}

theorem retained {r : Bill} (base : r.base ≤ n) (paid : r.fee ≤ cap (n-r.base)) :
    n - (r.base + cap (n-r.base)) + (cap (n-r.base) - r.fee) + r.base + r.fee = n :=
  (afterRefund base (Nat.sub_le _ _) paid).2

theorem lowerBound (h : Run n trace left) : need trace ≤ n ∧ expense trace + left = n := by
  induction h with
  | stop => simp [expense,need]
  | @next n b tail left base child rest ih =>
    have eq := retained (r := b) base child
    rw [exactCap] at child
    rw [expense,need]
    omega

theorem sufficient (budget : need trace ≤ n) : ∃ left, Run n trace left := by
  induction trace generalizing n with
  | nil => exact ⟨_,.stop⟩
  | cons b tail ih =>
    rw [need] at budget
    have base : b.base ≤ n := by omega
    have paid : b.fee ≤ cap (n-b.base) := (exactCap _ _).mpr (by omega)
    have enough := retained (r := b) base paid
    have small : need tail ≤ n - (b.base + cap (n-b.base)) + (cap (n-b.base) - b.fee) := by omega
    obtain ⟨left,h⟩ := ih small
    exact ⟨left,.next base paid h⟩

theorem exactRun : Run n trace left ↔ need trace ≤ n ∧ expense trace + left = n := by
  refine ⟨lowerBound,fun ⟨ok,eq⟩ => ?_⟩
  obtain ⟨actual,h⟩ := sufficient ok
  have := (lowerBound h).2
  exact (show actual = left by omega) ▸ h

theorem unique {a b : Nat} (x : Run n trace a) (y : Run n trace b) : a = b := by
  have eq := (lowerBound x).2
  have eq' := (lowerBound y).2
  omega

theorem refund (h : Run n trace left) {more : Nat} (le : n ≤ more) :
    Run more trace (left+(more-n)) := by
  obtain ⟨fits,sum⟩ := lowerBound h
  rw [exactRun]
  omega

theorem minimum (trace : List Bill) : (∃ left, Run n trace left) ↔ need trace ≤ n :=
  ⟨fun ⟨_,h⟩ => (lowerBound h).1,sufficient⟩

theorem joinExpense (front tail : List Bill) :
    expense (front ++ tail) = expense front + expense tail := by
  induction front with
  | nil => simp [expense]
  | cons b front ih =>
    simp only [List.cons_append,expense,ih,Nat.add_assoc]

theorem joinNeed (front tail : List Bill) :
    need (front ++ tail) = max (need front) (expense front + need tail) := by
  induction front with
  | nil => simp [expense,need]
  | cons b front ih =>
    rw [List.cons_append,need,need,expense,ih]
    omega

end Ghost.Meter

#print axioms Ghost.Meter.retained
#print axioms Ghost.Meter.lowerBound
#print axioms Ghost.Meter.sufficient
#print axioms Ghost.Meter.exactRun
#print axioms Ghost.Meter.unique
#print axioms Ghost.Meter.refund
#print axioms Ghost.Meter.minimum
#print axioms Ghost.Meter.joinExpense
#print axioms Ghost.Meter.joinNeed
