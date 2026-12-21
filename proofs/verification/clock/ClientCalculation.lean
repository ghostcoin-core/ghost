import WideResult

namespace Ghost.Clock

set_option exponentiation.threshold 512

def computedWord (v : Nat) (k : Int) (i : Nat) :=
  if 0 ≤ k then shl v k.toNat i else shr v (min (-k).toNat 512) i

def calculated (p : Profile) (e : Int) :=
  multiply 4 (divide 256 maxValue (start p)).1 (adjustment (fraction e)) 0

def produced (p : Profile) (e : Int) (y : Nat) :=
  y < 2^512 ∧ ∀ i < 8, lane y i =
    computedWord (calculated p e) (shifts e - 16) i

theorem producedLane (p : Profile) (e : Int) (i : Nat) :
    computedWord (calculated p e) (shifts e - 16) i =
      lane (clientScale (product p e) (shifts e - 16)) i := by
  have fits : product p e < 2^512 :=
    Nat.lt_trans (productRange p e).2 (Nat.pow_lt_pow_right (by decide) (by decide))
  rw [calculated,(anchorDivision p).1,fullProduct,computedWord,clientScale]
  split
  · exact leftWord _ _ _
  · exact rightWord fits _ _

theorem uniqueResult (p : Profile) {e : Int} (h : shifts e < 256) :
    ∃ y, produced p e y ∧ ∀ z, produced p e z → z = y := by
  refine ⟨clientScale (product p e) (shifts e - 16),
    ⟨clientLane p h,fun i _ => (producedLane p e i).symm⟩,?_⟩
  intro z hz
  exact allLanes hz.1 (clientLane p h) (fun i hi => (hz.2 i hi).trans (producedLane p e i))

def narrowResult (y : Nat) : Nat :=
  let cap := (divide 256 maxValue minimum).1
  if lane y 4 = 0 ∧ lane y 5 = 0 ∧ lane y 6 = 0 ∧ lane y 7 = 0 ∧ y%width ≤ cap
  then max (y%width) 1 else cap

theorem clipResult {y : Nat} (size : y < 2^512) : narrowResult y = clip y := by
  have low : (lane y 4 = 0 ∧ lane y 5 = 0 ∧ lane y 6 = 0 ∧ lane y 7 = 0) ↔ y < width := by
    rw [← narrowFits size]
    constructor
    · rintro ⟨a,b,c,d⟩ i lower upper
      have range : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases range with h|h|h|h <;> rw [h] <;> assumption
    · intro zero
      exact ⟨zero _ (by decide) (by decide),zero _ (by decide) (by decide),
        zero _ (by decide) (by decide),zero _ (by decide) (by decide)⟩
  simp only [narrowResult,(anchorDivision .fast).2]
  rw [← exactNarrow]
  by_cases good : y < width
  · obtain ⟨a,b,c,d⟩ := low.mpr good
    simp only [a,b,c,d,true_and,Nat.mod_eq_of_lt good,show y < 2^256 from good]
  · have high := mt low.mp good
    unfold width at good
    split <;> split <;> first | contradiction | rfl | omega

theorem fromWords (p : Profile) {e : Int} (small : shifts e < 256) {y : Nat}
    (result : produced p e y) : narrowResult y = target p e := by
  have same := allLanes result.1 (clientLane p small)
    (fun i hi => (result.2 i hi).trans (producedLane p e i))
  rw [clipResult result.1,same,(clampShift (productRange p e).2 _).2]
  rfl

theorem clientArithmetic (p : Profile) (e : Int) (y : Nat)
    (steps : shifts e < 256 → produced p e y) :
    let v := if shifts e ≥ 256 then (divide 256 maxValue minimum).1 else narrowResult y
    max minimum (divide 256 maxValue v).1 = difficulty p e := by
  have exactTarget :
      (if shifts e ≥ 256 then (divide 256 maxValue minimum).1 else narrowResult y) = clientTarget p e := by
    rw [exactClientTarget]
    split
    · exact (anchorDivision p).2.trans (upperClamp p (by assumption)).symm
    · have h : shifts e < 256 := by omega
      exact fromWords p h (steps h)
  dsimp only
  rw [exactTarget,finalDivision,Nat.max_eq_right (exactQuotient p e).2.1]

end Ghost.Clock

#print axioms Ghost.Clock.producedLane
#print axioms Ghost.Clock.uniqueResult
#print axioms Ghost.Clock.clipResult
#print axioms Ghost.Clock.fromWords
#print axioms Ghost.Clock.clientArithmetic
