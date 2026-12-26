import MemRules

namespace Ghost.VMMemory

def words (n : Nat) := (n+31)/32
def align (n : Nat) := words n * 32

theorem params : modulus = 18446744073709551616 ∧ cap = (2^32-1)*32 ∧
    linear = 3 ∧ divisor = 512 ∧ maxInit = 49152 ∧ coldCost = 2500 := by decide

theorem capFit : cap < modulus ∧ cap < 2^63 := by decide

theorem zeroFit : 0 < modulus := by decide

theorem lowSmall {n : Nat} (small : n < modulus) : low n = n := Nat.mod_eq_of_lt small

theorem lowBound (n : Nat) : low n < modulus := Nat.mod_lt _ zeroFit

theorem subSmall {x y : Nat} (small : x < modulus) (enough : y ≤ x) :
    sub64 x y = x-y := by
  rw [sub64,low,show x+modulus-y = (x-y)+modulus by omega,Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem addExact (x y : Nat) :
    safeAdd x y = if x+y < modulus then some (x+y) else none := by
  unfold safeAdd
  by_cases fit : x+y < modulus
  · simp [Nat.div_eq_of_lt fit,fit,lowSmall fit]
  · have large : (x+y)/modulus ≠ 0 := by unfold modulus at *; omega
    simp [large,fit]

theorem mulExact (x y : Nat) :
    safeMul x y = if x*y < modulus then some (x*y) else none := by
  unfold safeMul
  by_cases fit : x*y < modulus
  · simp [Nat.div_eq_of_lt fit,fit,lowSmall fit]
  · have large : (x*y)/modulus ≠ 0 := by unfold modulus at *; omega
    simp [large,fit]

theorem addSome {x y : Nat} (h : x+y < modulus) : safeAdd x y = some (x+y) := by
  rw [addExact,if_pos h]

theorem mulSome {x y : Nat} (h : x*y < modulus) : safeMul x y = some (x*y) := by
  rw [mulExact,if_pos h]

theorem paid {gas cost left : Nat} :
    useGas gas cost = some left ↔ cost ≤ gas ∧ left = gas-cost := by
  unfold useGas
  split <;> simp <;> omega

theorem wordExact {n : Nat} (fits : n < modulus) : wordCount n = words n := by
  unfold wordCount words modulus at *
  split <;> omega

theorem leastWords (n k : Nat) : words n ≤ k ↔ n ≤ k*32 := by unfold words; omega

theorem aligned (n : Nat) : n ≤ align n ∧ align n < n+32 ∧ align n % 32 = 0 := by
  unfold align words
  omega

theorem alignedExact {n : Nat} (multiple : n%32 = 0) :
    words n = n/32 ∧ align n = n := by
  unfold align words
  omega

theorem capExact (n : Nat) : align n ≤ cap ↔ n ≤ cap := by
  unfold align words cap
  omega

theorem roundingExact (n : Nat) : align n < modulus ↔ n ≤ modulus - 32 := by
  unfold align words modulus
  omega

theorem roundFits {n : Nat} (fits : n < modulus) :
    safeMul (wordCount n) 32 =
      if n ≤ modulus-32 then some (align n) else none := by
  rw [wordExact fits,mulExact]
  change (if align n < modulus then some (align n) else none) = _
  simp only [roundingExact]

-- The final accepted raw size has exactly 2^32 - 1 words.
theorem boundaries : words cap = 4294967295 ∧ words (cap+1) = 4294967296 ∧
    align (modulus-32) = modulus-32 ∧ align (modulus-31) = modulus ∧
    wordCount (modulus-1) = 576460752303423488 := by decide

end Ghost.VMMemory

#print axioms Ghost.VMMemory.params
#print axioms Ghost.VMMemory.capFit
#print axioms Ghost.VMMemory.zeroFit
#print axioms Ghost.VMMemory.lowSmall
#print axioms Ghost.VMMemory.lowBound
#print axioms Ghost.VMMemory.subSmall
#print axioms Ghost.VMMemory.addExact
#print axioms Ghost.VMMemory.mulExact
#print axioms Ghost.VMMemory.addSome
#print axioms Ghost.VMMemory.mulSome
#print axioms Ghost.VMMemory.paid
#print axioms Ghost.VMMemory.wordExact
#print axioms Ghost.VMMemory.leastWords
#print axioms Ghost.VMMemory.aligned
#print axioms Ghost.VMMemory.alignedExact
#print axioms Ghost.VMMemory.capExact
#print axioms Ghost.VMMemory.roundingExact
#print axioms Ghost.VMMemory.roundFits
#print axioms Ghost.VMMemory.boundaries
