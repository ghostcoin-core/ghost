import Halving

namespace Ghost.Emission

theorem firstReward (p : Profile) : payout p 0 = initial p := by
  have tail := (profiles p).2.2.2.2.1
  simp [payout, decayFormula, firstFraction, topScale, Nat.max_eq_left tail]

theorem tailFromSix {p : Profile} {e : Nat} (late : 6 * period p ≤ e) :
    payout p e = floorReward p := by
  have h := (Nat.le_div_iff_mul_le (profiles p).1).mpr late
  exact Nat.max_eq_right (atTail p _ h)

theorem higherQuotient {p : Profile} {r a b : Nat} (le : a ≤ b) :
    decayed p b r ≤ decayed p a r := by
  have l : 128 + min a shiftMax ≤ 128 + min b shiftMax := by omega
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) l) (Nat.pow_pos (by decide))

theorem payoutOrder (p : Profile) {e f : Nat} (le : e ≤ f) :
    payout p f ≤ payout p e := by
  have h := (profiles p).1
  have eq := Nat.div_le_div_right (c := period p) le
  have er := Nat.mod_lt e h
  have fr := Nat.mod_lt f h
  apply Nat.max_le.mpr
  refine ⟨?_, Nat.le_max_right ..⟩
  by_cases late : 6 ≤ f / period p
  · exact Nat.le_trans (atTail p _ late) (Nat.le_max_right ..)
  apply Nat.le_trans _ (Nat.le_max_left ..)
  rcases Nat.eq_or_lt_of_le eq with same | more
  · have index : e % period p ≤ f % period p := by
      rw [Nat.mod_eq_sub_mul_div, Nat.mod_eq_sub_mul_div, same]
      omega
    rw [same]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (withinPeriod index fr))
  · exact Nat.le_trans (higherQuotient more) (acrossPeriods er (by omega) _)

theorem noIncrease (p : Profile) {a b : Nat} (positive : 0 < a) (later : a ≤ b) :
    reward p b ≤ reward p a := by
  rw [reward, if_neg (by omega), reward, if_neg (by omega)]
  exact payoutOrder p (by omega)

theorem genesisAndFirst (p : Profile) : reward p 0 = 0 ∧ reward p 1 = initial p := by
  simp only [reward, if_pos, Nat.one_ne_zero, if_false, Nat.sub_self, firstReward, and_self]

theorem interval (p : Profile) (e : Nat) :
    floorReward p ≤ payout p e ∧ payout p e ≤ initial p := by
  have h := payoutOrder p (Nat.zero_le e)
  rw [firstReward] at h
  exact ⟨Nat.le_max_right .., h⟩

end Ghost.Emission

#print axioms Ghost.Emission.firstReward
#print axioms Ghost.Emission.tailFromSix
#print axioms Ghost.Emission.higherQuotient
#print axioms Ghost.Emission.payoutOrder
#print axioms Ghost.Emission.noIncrease
#print axioms Ghost.Emission.genesisAndFirst
#print axioms Ghost.Emission.interval
