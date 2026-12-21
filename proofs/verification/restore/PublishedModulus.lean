import PublicPeriod

namespace Ghost.PIR

theorem pigeonhole {n d : Nat} {f : Nat → Nat} (fit : ∀ i < n, f i < d)
    (unique : ∀ i < n, ∀ j < n, f i = f j → i = j) : n ≤ d := by
  induction n generalizing d f with
  | zero => omega
  | succ n ih =>
    have last := fit n (by omega)
    cases d with
    | zero => omega
    | succ d =>
      let g := fun i => if f i = d then f n else f i
      have before : ∀ i < n, f i ≠ f n :=
        fun i lt same => (Nat.ne_of_lt lt) (unique i (by omega) n (by omega) same)
      have room : ∀ i < n, g i < d := by
        intro i lt
        have diff := before i lt
        have small := fit i (by omega)
        unfold g
        split <;> omega
      have injective : ∀ i < n, ∀ j < n, g i = g j → i = j := by
        intro i ilt j jlt eq
        have first := before i ilt
        have second := before j jlt
        apply unique i (by omega) j (by omega)
        unfold g at eq
        split at eq <;> split at eq <;> omega
      exact Nat.succ_le_succ (ih room injective)

variable {d i j : Nat}

theorem distinct (size : 1 < d) (dv : d ∣ q) (lt : i < j) (bound : j < period) :
    witness^i % d ≠ witness^j % d := by
  intro eq
  have ret : witness^(j+(period-i)) % d = 1 := by
    rw [Nat.pow_add,Nat.mul_mod,← eq,← Nat.mul_mod,← Nat.pow_add,
      Nat.add_sub_of_le (by omega : i ≤ period),verifiedPeriod size dv]
  have divides := periodDivides size dv (by omega) ret
  obtain ⟨k,atK⟩ := divides
  unfold period at *
  omega

theorem divisorBound (dv : d ∣ q) (size : 1 < d) : period ≤ d := by
  apply pigeonhole (f := fun i => witness^i%d)
  · exact fun i _ => Nat.mod_lt _ (by omega)
  · intro i small j small' eq
    rcases Nat.lt_trichotomy i j with lt|same|gt
    · exact False.elim (distinct size dv lt small' eq)
    · exact same
    · exact False.elim (distinct size dv gt small eq.symm)

theorem prime : 1 < q ∧ ∀ d, d ∣ q → d = 1 ∨ d = q := by
  refine ⟨by decide,?_⟩
  intro d dv
  obtain ⟨other,eq⟩ := dv
  have positive : 0 < d*other := eq ▸ qPositive
  have x := Nat.pos_of_mul_pos_right positive
  have y := Nat.pos_of_mul_pos_left positive
  by_cases one : d = 1
  · exact Or.inl one
  by_cases second : other = 1
  · rw [second,Nat.mul_one] at eq
    exact Or.inr eq.symm
  have left := divisorBound (show d ∣ q from ⟨other,eq⟩) (by omega)
  have right := divisorBound (show other ∣ q from ⟨d,by rw [Nat.mul_comm,eq]⟩) (by omega)
  have big := Nat.mul_le_mul left right
  rw [← eq] at big
  exact False.elim ((by decide : ¬ period * period ≤ q) big)

end Ghost.PIR

#print axioms Ghost.PIR.pigeonhole
#print axioms Ghost.PIR.distinct
#print axioms Ghost.PIR.divisorBound
#print axioms Ghost.PIR.prime
