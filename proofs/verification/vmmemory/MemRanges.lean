import MemMath

namespace Ghost.VMMemory

def region (offset count : Nat) := if count = 0 then 0 else offset+count

-- The two regions of a CALL and the source and destination of MCOPY
-- independently contribute to the required byte length.
def need (a : Args) : Shape → Nat
  | .region i j => region (a i) (a j)
  | .fixed i n => region (a i) n
  | .move i j k => max (region (a i) (a k)) (region (a j) (a k))
  | .pair i j k l => max (region (a i) (a j)) (region (a k) (a l))

def spans (a : Args) : Shape → List (Nat × Nat)
  | .region i j => [(a i,a j)]
  | .fixed i n => [(a i,n)]
  | .move i j k => [(a i,a k),(a j,a k)]
  | .pair i j k l => [(a i,a j),(a k,a l)]

def sizes : Shape → List Nat
  | .region _ j => [j]
  | .fixed _ _ => []
  | .move _ _ k => [k]
  | .pair _ j _ l => [j,l]

theorem lengthLe (x n : Nat) : n ≤ region x n := by
  unfold region
  split <;> omega

theorem regionLe (x n bytes : Nat) :
    region x n ≤ bytes ↔ (n ≠ 0 → x+n ≤ bytes) := by
  unfold region
  split <;> omega

theorem sizeLe (a : Args) (shape : Shape) (i : Nat) (member : i ∈ sizes shape) :
    a i ≤ need a shape := by
  cases shape with
  | region x n => simp [sizes] at member; subst i; exact lengthLe _ _
  | fixed => simp [sizes] at member
  | move x y n =>
    simp [sizes] at member
    subst i
    exact Nat.le_trans (lengthLe _ _) (Nat.le_max_left _ _)
  | pair x n y m =>
    simp [sizes] at member
    rcases member with rfl|rfl
    · exact Nat.le_trans (lengthLe _ _) (Nat.le_max_left _ _)
    · exact Nat.le_trans (lengthLe _ _) (Nat.le_max_right _ _)

theorem exactRange (a : Args) (shape : Shape) (n : Nat) :
    need a shape ≤ n ↔ ∀ p ∈ spans a shape, p.2 ≠ 0 → p.1+p.2 ≤ n := by
  cases shape <;> simp [need,spans,Nat.max_le,regionLe]

theorem noLength (offset : Nat) : end64 offset 0 = some 0 := by
  simp [end64,Nat.not_le_of_gt zeroFit]

theorem lastByte (offset size : Nat) :
    end64 offset size =
      if region offset size < modulus then some (region offset size) else none := by
  by_cases z : size = 0
  · subst size
    simp [noLength,region,zeroFit]
  simp only [end64,region,z,↓reduceIte]
  by_cases big : size ≥ modulus
  · rw [if_pos big,if_neg (by omega)]
  rw [if_neg big]
  by_cases high : offset ≥ modulus
  · rw [if_pos high,if_neg (by omega)]
  rw [if_neg high]
  by_cases fits : offset+size < modulus
  · simp only [lowSmall fits,if_pos fits]
    rw [if_neg (by omega)]
  · have wrap : low (offset+size) < offset := by
      unfold low modulus at *
      omega
    simp [wrap,fits]

theorem both (x n y m : Nat) :
    ((end64 x n).bind fun a => (end64 y m).bind fun b =>
      some (if a > b then a else b)) =
    if max (region x n) (region y m) < modulus then
      some (max (region x n) (region y m)) else none := by
  simp only [lastByte]
  by_cases first : region x n < modulus
  · by_cases next : region y m < modulus
    · have fit : max (region x n) (region y m) < modulus := by omega
      simp only [first,next,fit,↓reduceIte,Option.bind_some,Option.some.injEq]
      split <;> omega
    · have bad : ¬ max (region x n) (region y m) < modulus := by omega
      simp [first,next,bad]
  · have bad : ¬ max (region x n) (region y m) < modulus := by omega
    simp [first,bad]

theorem overlap (x y n : Nat) :
    region (if y > x then y else x) n = max (region x n) (region y n) := by
  unfold region
  by_cases zero : n = 0
  · simp [zero]
  · simp only [zero,↓reduceIte]
    split <;> omega

theorem measured (a : Args) (s : Shape) :
    measure a s = if need a s < modulus then some (need a s) else none := by
  cases s with
  | region i j => exact lastByte _ _
  | fixed i n => exact lastByte _ _
  | move i j k => simp only [measure,lastByte,overlap,need]
  | pair i j k l => exact both _ _ _ _

theorem sized (a : Args) (s : Shape) :
    rounded a s = if need a s ≤ modulus-32 then some (align (need a s)) else none := by
  rw [rounded,measured]
  split
  next fits =>
    rw [Option.bind_some]
    exact roundFits fits
  next large =>
    have outside : ¬ need a s ≤ modulus-32 := by unfold modulus at *; omega
    simp [outside]

theorem sizedSmall {a : Args} {s : Shape} (small : need a s ≤ cap) :
    rounded a s = some (align (need a s)) := by
  rw [sized,if_pos (Nat.le_trans small (show cap ≤ modulus-32 by decide))]

theorem readBound {a : Args} {s : Shape} {n : Nat}
    (fits : need a s ≤ n) (bound : n ≤ cap)
    {offset size : Nat} (member : (offset,size) ∈ spans a s) (nonzero : size ≠ 0) :
    offset < 2^63 ∧ size < 2^63 ∧ offset+size ≤ n := by
  have sum : offset+size ≤ n := (exactRange a s n).mp fits _ member nonzero
  have capacity := capFit.2
  omega

end Ghost.VMMemory

#print axioms Ghost.VMMemory.lengthLe
#print axioms Ghost.VMMemory.regionLe
#print axioms Ghost.VMMemory.sizeLe
#print axioms Ghost.VMMemory.exactRange
#print axioms Ghost.VMMemory.noLength
#print axioms Ghost.VMMemory.lastByte
#print axioms Ghost.VMMemory.both
#print axioms Ghost.VMMemory.overlap
#print axioms Ghost.VMMemory.measured
#print axioms Ghost.VMMemory.sized
#print axioms Ghost.VMMemory.sizedSmall
#print axioms Ghost.VMMemory.readBound
