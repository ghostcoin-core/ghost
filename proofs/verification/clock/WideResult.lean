import WideWords

namespace Ghost.Clock

set_option exponentiation.threshold 512

theorem outside {v b : Nat} (size : v < 2^512) (limit : 512 ≤ b) : v.testBit b = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le size (Nat.pow_le_pow_right (by decide) limit))

theorem rightWord {v : Nat} (size : v < 2^512) (shift i : Nat) :
    shr v shift i = lane (v >>> shift) i := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [bitLane,Nat.testBit_shiftRight]
  simp only [shr]
  split
  · simp [outside size (show 512 ≤ shift + (64*i+b) by omega)]
  split
  · rw [Nat.testBit_or,bitHigh,bitSmall]
    by_cases inside : b < 64
    · by_cases low : shift%64+b < 64
      · simp [inside,low, show ¬64-shift%64 ≤ b by omega,
          show 64*(i+shift/64)+(shift%64+b) = shift+(64*i+b) by omega]
      · simp [inside,low, show 64-shift%64 ≤ b by omega,
          show 64*(i+shift/64+1)+(b-(64-shift%64)) = shift+(64*i+b) by omega]
    · simp [inside,show ¬shift%64+b < 64 by omega]
  · rw [bitHigh]
    by_cases inside : b < 64
    · by_cases low : shift%64+b < 64
      · simp [inside,low,show 64*(i+shift/64)+(shift%64+b) = shift+(64*i+b) by omega]
      · simp [inside,low,outside size (show 512 ≤ shift+(64*i+b) by omega)]
    · simp [inside,show ¬shift%64+b < 64 by omega]

theorem atBit (v i : Nat) : (lane v (i/64)).testBit (i%64) = v.testBit i := by
  rw [bitLane,Nat.div_add_mod]
  simp [Nat.mod_lt i (by decide : 0 < 64)]

theorem allLanes {x y : Nat} (hx : x < 2^512) (hy : y < 2^512)
    (same : ∀ i < 8, lane x i = lane y i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases limit : 512 ≤ i
  · rw [outside hx limit,outside hy limit]
  · rw [← atBit x i,← atBit y i,same _ (by omega)]

theorem narrowFits {v : Nat} (size : v < 2^512) :
    (∀ i, 4 ≤ i → i < 8 → lane v i = 0) ↔ v < width := by
  constructor
  · intro zero
    have eq : v = v%width := by
      apply Nat.eq_of_testBit_eq
      intro b
      rw [width,Nat.testBit_mod_two_pow]
      by_cases low : b < 256
      · simp [low]
      by_cases top : 512 ≤ b
      · simp [outside size top]
      have gone : v.testBit b = false := by
        rw [← atBit v b,zero _ (by omega) (by omega)]
        simp
      simp [gone]
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq eq) (Nat.mod_lt v (by decide : 0 < width))
  · intro fits i lo _
    apply Nat.eq_of_testBit_eq
    intro b
    have h : v.testBit (64*i+b) = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [bitLane,h]

end Ghost.Clock

#print axioms Ghost.Clock.outside
#print axioms Ghost.Clock.rightWord
#print axioms Ghost.Clock.atBit
#print axioms Ghost.Clock.allLanes
#print axioms Ghost.Clock.narrowFits
