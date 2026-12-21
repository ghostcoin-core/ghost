import WideProduct

namespace Ghost.Clock

def lane (v i : Nat) := (v >>> (64*i))%limb

-- Read the output word written in each iteration of wide_shl and
-- wide_shr. The destination starts at zero. The branch guards also
-- prevent a shift by 64 in a machine word.
def shl (v shift i : Nat) :=
  let offset := shift/64
  let b := shift%64
  if i < offset then 0
  else
    let word := (lane v (i-offset) <<< b)%limb
    if 0 < b ∧ offset < i then word ||| (lane v (i-offset-1) >>> (64-b))
    else word

def shr (v shift i : Nat) :=
  let offset := shift/64
  let b := shift%64
  if 8-offset ≤ i then 0
  else
    let word := lane v (i+offset) >>> b
    if 0 < b ∧ i+offset+1 < 8 then word ||| ((lane v (i+offset+1) <<< (64-b))%limb)
    else word

theorem bitLane (v i b : Nat) :
    (lane v i).testBit b = (decide (b < 64) && v.testBit (64*i+b)) := by
  rw [lane,limb,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem bitSmall (v i s b : Nat) : ((lane v i <<< s)%limb).testBit b =
    (decide (b < 64) && (decide (s ≤ b) && v.testBit (64*i + (b-s)))) := by
  rw [limb,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,bitLane]
  by_cases lt : b < 64
  · simp only [decide_eq_true lt,decide_eq_true (show b-s < 64 by omega),Bool.true_and]
  · simp only [decide_eq_false lt,Bool.false_and]

theorem bitHigh (v i s b : Nat) : (lane v i >>> s).testBit b =
    (decide (s + b < 64) && v.testBit (64*i + (s+b))) := by
  rw [Nat.testBit_shiftRight,bitLane]

theorem boundedSteps (shift i : Nat) (index : i < 8) :
    shift%64 < 64 ∧ (0 < shift%64 → 0 < 64-shift%64 ∧ 64-shift%64 < 64) ∧
    (shift/64 ≤ i → i-shift/64 < 8 ∧ (shift/64 < i → i-shift/64-1 < 8)) ∧
    (i < 8-shift/64 → i+shift/64 < 8) := by omega

theorem leftWord (v shift i : Nat) : shl v shift i = lane (v <<< shift) i := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [bitLane,Nat.testBit_shiftLeft]
  simp only [shl]
  split
  · by_cases lt : b < 64
    · simp [lt,show ¬64*i+b ≥ shift by omega]
    · simp [lt]
  split
  · rename_i extra
    rw [Nat.testBit_or,bitSmall,bitHigh]
    by_cases inside : b < 64
    · have en : 64*i+b ≥ shift := by omega
      by_cases high : shift%64 ≤ b
      · have no : ¬64-shift%64+b < 64 := by omega
        simp [inside,en,high,no,show 64*(i-shift/64)+(b-shift%64) = 64*i+b-shift by omega]
      · have yes : 64-shift%64+b < 64 := by omega
        simp [inside,en,high,yes,show 64*(i-shift/64-1)+(64-shift%64+b) = 64*i+b-shift by omega]
    · simp [inside,show ¬64-shift%64+b < 64 by omega]
  · rw [bitSmall]
    by_cases inside : b < 64
    · by_cases high : shift%64 ≤ b
      · simp [inside,high,show 64*i+b ≥ shift by omega,
          show 64*(i-shift/64)+(b-shift%64) = 64*i+b-shift by omega]
      · simp [inside,high,show ¬64*i+b ≥ shift by omega]
    · simp [inside]

end Ghost.Clock

#print axioms Ghost.Clock.bitLane
#print axioms Ghost.Clock.bitSmall
#print axioms Ghost.Clock.bitHigh
#print axioms Ghost.Clock.boundedSteps
#print axioms Ghost.Clock.leftWord
