import Radix

namespace Ghost.Units

def leading : List Nat → List Nat
  | 0::ds => leading ds
  | ds => ds

def minimal (ds : List Nat) := if (leading ds).isEmpty then [0] else leading ds

def trailing (ds : List Nat) := (leading ds.reverse).reverse

def padded (width : Nat) (ds : List Nat) := ds ++ List.replicate (width-ds.length) 0

variable {xs : List Nat} {b : Nat}

theorem leadingDecomposition (xs : List Nat) :
    ∃ k, xs = List.replicate k 0 ++ leading xs := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons d ds ih =>
    cases d with
    | zero =>
      obtain ⟨k,h⟩ := ih
      exact ⟨k+1,by rw [leading,List.replicate_succ,List.cons_append,← h]⟩
    | succ => exact ⟨0,rfl⟩

theorem recoverFraction (ds : List Nat) : padded ds.length (trailing ds) = ds := by
  obtain ⟨k,h⟩ := leadingDecomposition ds.reverse
  have eq : ds = trailing ds ++ List.replicate k 0 := by
    simpa [trailing] using congrArg List.reverse h
  have len := congrArg List.length eq
  simp only [List.length_append,List.length_replicate] at len
  rw [padded,show ds.length - (trailing ds).length = k by omega,← eq]

theorem leadingValue (base : Nat) (ds : List Nat) : value base (leading ds) = value base ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases d with
    | zero => simp [leading,value,ih]
    | succ => rfl

theorem minimalValue (base : Nat) (ds : List Nat) : value base (minimal ds) = value base ds := by
  rw [←leadingValue base ds]
  unfold minimal
  split
  · rename_i empty
    simp at empty
    rw [empty]
    simp [value]
  · rfl

theorem preservesValid (ok : Valid b xs) : Valid b (leading xs) := by
  obtain ⟨k,h⟩ := leadingDecomposition xs
  intro d mem
  exact ok d (by rw [h]; exact List.mem_append_right _ mem)

theorem trailingValid (ok : Valid b xs) : Valid b (trailing xs) := by
  intro d mem
  have valid : Valid b xs.reverse := by simpa [Valid] using ok
  exact preservesValid valid d (List.mem_reverse.mp mem)

theorem trailingBound (ds : List Nat) : (trailing ds).length ≤ ds.length := by
  have len := congrArg List.length (recoverFraction ds)
  simp only [padded,List.length_append,List.length_replicate] at len
  omega

theorem minimalValid (pos : 0 < b) (ok : Valid b xs) : Valid b (minimal xs) := by
  unfold minimal
  split
  · simpa [Valid] using pos
  · exact preservesValid ok

theorem nonempty (ds : List Nat) : minimal ds ≠ [] := by
  simp only [minimal,List.isEmpty_iff]
  split <;> simp_all

theorem noLeading (ds : List Nat) : (leading ds).head? ≠ some 0 := by
  induction ds with
  | nil => simp [leading]
  | cons d ds ih => cases d <;> simp [leading,ih]

theorem canonicalWhole (ds : List Nat) :
    minimal ds = [0] ∨ (minimal ds).head? ≠ some 0 := by
  unfold minimal
  split
  · exact Or.inl rfl
  · exact Or.inr (noLeading ds)

theorem noTrailing (ds : List Nat) :
    (trailing ds).getLast? ≠ some 0 := by simpa [trailing] using noLeading ds.reverse

theorem paddedValue (base width : Nat) (ds : List Nat) :
    value base (padded width ds) = value base ds * base^(width-ds.length) := by
  have zero (k : Nat) : value base (List.replicate k 0) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,value,ih]
  simp only [padded,concatenate,List.length_replicate,zero,Nat.add_zero]

end Ghost.Units

#print axioms Ghost.Units.leadingDecomposition
#print axioms Ghost.Units.recoverFraction
#print axioms Ghost.Units.leadingValue
#print axioms Ghost.Units.minimalValue
#print axioms Ghost.Units.preservesValid
#print axioms Ghost.Units.trailingValid
#print axioms Ghost.Units.trailingBound
#print axioms Ghost.Units.minimalValid
#print axioms Ghost.Units.nonempty
#print axioms Ghost.Units.noLeading
#print axioms Ghost.Units.canonicalWhole
#print axioms Ghost.Units.noTrailing
#print axioms Ghost.Units.paddedValue
