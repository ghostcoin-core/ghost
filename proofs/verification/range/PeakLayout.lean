import Std

namespace Ghost.Range

-- List the heights of the peaks from largest to smallest. The
-- implementation starts with bit 63 and visits all 64 positions.
def heights (count : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => if count.testBit n then n :: heights count n else heights count n

def size : List Nat → Nat
  | [] => 0
  | k::ks => 2^k + size ks

def peaks (count : Nat) := heights count 64

theorem appendSize (xs ys : List Nat) : size (xs++ys) = size xs + size ys := by
  induction xs with
  | nil => simp [size]
  | cons k ks ih => simp only [List.cons_append,size,ih,Nat.add_assoc]

theorem bitTest (count h : Nat) :
    count.testBit h = decide ((count >>> h) % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]

theorem covered (count bits : Nat) : size (heights count bits) = count % 2^bits := by
  induction bits with
  | zero => simp [heights,size,Nat.mod_one]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mod_mul,heights,Nat.testBit_eq_decide_div_mod_eq]
    by_cases on : count / 2^k % 2 = 1
    · rw [on,if_pos (by decide),size,ih,Nat.mul_one,Nat.add_comm]
    · have off : count / 2^k % 2 = 0 := by omega
      rw [off,if_neg (by decide),ih,Nat.mul_zero,Nat.add_zero]

theorem totalLeaves {count : Nat} (fits : count < 2^64) : size (peaks count) = count :=
  (covered count 64).trans (Nat.mod_eq_of_lt fits)

theorem peakLimit (count bits : Nat) :
    (heights count bits).length ≤ bits ∧ ∀ h ∈ heights count bits, h < bits := by
  induction bits with
  | zero => simp [heights]
  | succ k ih =>
    obtain ⟨len,smaller⟩ := ih
    rw [heights]
    split
    · rw [List.length_cons]
      refine ⟨by omega,?_⟩
      intro h inside
      rcases List.mem_cons.mp inside with eq | tail
      · omega
      · exact Nat.lt_succ_of_lt (smaller h tail)
    · exact ⟨by omega,fun h mem => Nat.lt_succ_of_lt (smaller h mem)⟩

theorem descending (count bits : Nat) :
    (heights count bits).Pairwise (fun a b => b < a) := by
  induction bits with
  | zero => exact .nil
  | succ k ih =>
    rw [heights]
    split
    · exact .cons (peakLimit count k).2 ih
    · exact ih

theorem nonempty {n : Nat} (positive : 0 < n) (fits : n < 2^64) : peaks n ≠ [] := by
  have full := totalLeaves fits
  intro empty
  rw [empty,size] at full
  omega

end Ghost.Range

#print axioms Ghost.Range.appendSize
#print axioms Ghost.Range.bitTest
#print axioms Ghost.Range.covered
#print axioms Ghost.Range.totalLeaves
#print axioms Ghost.Range.peakLimit
#print axioms Ghost.Range.descending
#print axioms Ghost.Range.nonempty
