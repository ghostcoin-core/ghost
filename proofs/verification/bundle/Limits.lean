import Candidate

namespace Ghost.Bundle

theorem distinctSizes (n m : Nat) : payloadBytes n = payloadBytes m ↔ n = m := by
  unfold payloadBytes bodyBytes
  omega

theorem wireFitsInt {n : Nat} (ok : n ≤ wireLimit) :
    n < 2^16 ∧ 1 + payloadBytes n < 2^31 ∧
    1 + payloadBytes n ≤ 2463501 := by
  unfold wireLimit at ok
  unfold payloadBytes fixedBytes bodyBytes
  omega

theorem distinctLimits :
    capacity blockLimit = 31 ∧ rootSlots = 232 ∧ wireLimit = 1408 ∧
    capacity blockLimit < rootSlots ∧ rootSlots < wireLimit ∧
    blockLimit < reserve rootSlots := by decide

theorem offsetInside {i n : Nat} (index : i < n) :
    fixedBytes ≤ payloadBytes i ∧ payloadBytes i + bodyBytes ≤ payloadBytes n := by
  unfold payloadBytes bodyBytes
  omega

theorem disjointBodies {i j : Nat} (before : i < j) :
    payloadBytes i + bodyBytes ≤ payloadBytes j := (offsetInside before).2

theorem counterWidth {out fee : Nat} (a : out < 2^96) (b : fee < 2^96) :
    out + fee < 2^97 ∧ out + fee < modulus := by
  unfold modulus
  omega

theorem firstCost {n : Nat} (pos : 0 < n) : firstGas ≤ reserve n := by
  rw [reserve, if_neg (Nat.ne_of_gt pos)]
  exact Nat.le_add_right ..

theorem enoughForOnlyOne {m n : Nat} (p : 0 < m) (q : 0 < n) :
    blockLimit < reserve m + reserve n :=
  Nat.lt_of_lt_of_le (by decide : blockLimit < firstGas + firstGas)
    (Nat.add_le_add (firstCost p) (firstCost q))

variable {σ : Type} {c d : Candidate σ} {xs ys : Trace σ} {checked : Bool} {beta : Nat}

theorem nonEmptyCount (ok : tryPack c checked beta xs = some d) :
    0 < xs.length := by
  have keep := (acceptedState ok).2.2.1
  obtain ⟨h, p, _, _⟩ := retainedIff.mp keep
  have := countBodies h
  have := Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp p)
  omega

theorem noSecondGroup (cap : c.room + c.used ≤ blockLimit)
    (ok : tryPack c checked beta xs = some d) (more : 0 < ys.length)
    {e : Candidate σ} (room : e.room ≤ d.room) (checked' : Bool) (beta' : Nat) :
    tryPack e checked' beta' ys = none := by
  have h := enoughForOnlyOne (nonEmptyCount ok) more
  have r := (acceptedState ok).2.2.2.1
  have low : e.room < reserve ys.length := by omega
  simp [tryPack, low]

theorem retainedValueBound {ps : List (Payment σ)} (n : ps.length ≤ 31)
    (word : ∀ p ∈ ps, p.amount < 2^96) : amounts ps < 2^101 := by
  suffices amounts ps ≤ ps.length * (2^96 - 1) by omega
  clear n
  induction ps with
  | nil => simp [amounts]
  | cons p ps ih =>
    have := word p (by simp)
    have := ih fun q h => word q (by simp [h])
    rw [amounts, List.length_cons, Nat.succ_mul]
    omega

end Ghost.Bundle

#print axioms Ghost.Bundle.distinctSizes
#print axioms Ghost.Bundle.wireFitsInt
#print axioms Ghost.Bundle.distinctLimits
#print axioms Ghost.Bundle.offsetInside
#print axioms Ghost.Bundle.disjointBodies
#print axioms Ghost.Bundle.counterWidth
#print axioms Ghost.Bundle.firstCost
#print axioms Ghost.Bundle.enoughForOnlyOne
#print axioms Ghost.Bundle.nonEmptyCount
#print axioms Ghost.Bundle.noSecondGroup
#print axioms Ghost.Bundle.retainedValueBound
