import ModulusCertificate

namespace Ghost.PIR

theorem smallPrime : ∀ p : Fin 14,
    (p.val = 2 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 7 ∨ p.val = 13) →
    ∀ i : Fin 14, 0 < i.val → i.val < p.val → Nat.gcd i.val p.val = 1 := by
  decide +kernel

variable {p m d k : Nat}

theorem coprimeIfAbsent (ok : smallFactor p) (absent : ¬ p ∣ m) : Nat.Coprime m p := by
  unfold smallFactor at ok
  have within := Nat.mod_lt m (by omega : 0 < p)
  have nonzero : m%p ≠ 0 := fun zero => absent (Nat.dvd_of_mod_eq_zero zero)
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec]
  exact smallPrime ⟨p,by omega⟩ ok ⟨m%p,by omega⟩ (by dsimp; omega) within

theorem mustBeOne (dv : m ∣ period) (no : ∀ p, smallFactor p → ¬ p ∣ m) : m = 1 := by
  have cp : ∀ p, smallFactor p → Nat.Coprime m p :=
    fun p ok => coprimeIfAbsent ok (no p ok)
  have all : Nat.Coprime m period := by
    rw [show period = 2^14 * 3^2 * 5 * 7 * 13 by decide]
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨⟨(cp 2 (by unfold smallFactor; decide)).pow_right 14,
      (cp 3 (by unfold smallFactor; decide)).pow_right 2⟩,
      cp 5 (by unfold smallFactor; decide)⟩,cp 7 (by unfold smallFactor; decide)⟩,
      cp 13 (by unfold smallFactor; decide)⟩
  exact all.eq_one_of_dvd dv

theorem repeats (size : 1 < d) (returns : witness^k % d = 1)
    {e : Nat} (dv : k ∣ e) : witness^e % d = 1 := by
  obtain ⟨c,rfl⟩ := dv
  rw [Nat.pow_mul,Nat.pow_mod,returns,Nat.one_pow,Nat.mod_eq_of_lt size]

theorem removeMultiple (size : 1 < d) (returns : witness^k % d = 1)
    {e : Nat} (endAt : witness^e % d = 1) :
    witness^(e%k) % d = 1 := by
  have prev := repeats size returns (Nat.dvd_mul_right k (e/k))
  calc
    _ = (witness^(e%k)%d * (witness^(k*(e/k))%d)) % d := by
      rw [prev,Nat.mul_one,Nat.mod_mod]
    _ = 1 := by rw [← Nat.mul_mod,← Nat.pow_add,Nat.mod_add_div,endAt]

theorem periodDivides (size : 1 < d) (dv : d ∣ q) (pos : 0 < k)
    (returns : witness^k % d = 1) : period ∣ k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have r := removeMultiple size returns (verifiedPeriod size dv)
    by_cases zero : period%k = 0
    · obtain ⟨m,eq⟩ := Nat.dvd_of_mod_eq_zero zero
      have right : m ∣ period := ⟨k,by rw [Nat.mul_comm,eq]⟩
      have one : m = 1 := by
        apply mustBeOne right
        intro p ok part
        have divides : k ∣ period/p := by rw [eq,Nat.mul_div_assoc k part]; exact Nat.dvd_mul_right _ _
        exact different size dv ok (repeats size returns divides)
      rw [one,Nat.mul_one] at eq
      exact ⟨1,by rw [Nat.mul_one,eq]⟩
    · have rem := Nat.mod_lt period pos
      have smaller := ih (period%k) rem (by omega) r
      have ge := Nat.le_of_dvd (by omega : 0 < period%k) smaller
      have le := Nat.mod_le period k
      have equal : period%k = period := by omega
      rw [equal] at rem
      have back := removeMultiple size (verifiedPeriod size dv) returns
      by_cases zero' : k%period = 0
      · exact Nat.dvd_of_mod_eq_zero zero'
      have lt := Nat.mod_lt k (by decide : 0 < period)
      have impossible := ih (k%period) (by omega) (by omega) back
      exact False.elim ((Nat.not_le_of_gt lt) (Nat.le_of_dvd (by omega) impossible))

end Ghost.PIR

#print axioms Ghost.PIR.smallPrime
#print axioms Ghost.PIR.coprimeIfAbsent
#print axioms Ghost.PIR.mustBeOne
#print axioms Ghost.PIR.repeats
#print axioms Ghost.PIR.removeMultiple
#print axioms Ghost.PIR.periodDivides
