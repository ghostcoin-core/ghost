namespace Ghost.CacheCut

-- Sizes and indices are natural numbers. A populated OnceLock retains the
-- original value, whatever the implementation of the node operation.
structure Row (α : Type) where
  length : Nat
  slot : Nat → Option α

abbrev Cache (α : Type) := Nat → Row α

def Row.resize (r : Row α) (len : Nat) : Row α :=
  ⟨len, fun i => if i < len ∧ i < r.length then r.slot i else none⟩

def Row.erase (r : Row α) (atIndex : Nat) : Row α :=
  { r with slot := fun i => if i = atIndex then none else r.slot i }

def Row.put (r : Row α) (atIndex : Nat) (a : α) : Row α :=
  { r with slot := fun i => if i = atIndex then some a else r.slot i }

def Row.truncated (r : Row α) : Prop := ∀ i, r.length ≤ i → r.slot i = none

theorem rowEq {r s : Row α} (width : r.length = s.length)
    (points : ∀ i, r.slot i = s.slot i) : r = s := by
  cases r
  cases s
  simp only [Row.mk.injEq]
  exact ⟨width,funext points⟩

-- The previous implementation always resized and cleared every row.
def sweepRow (r : Row α) (low last : Nat) :=
  ((r.resize (last + 1)).erase low).erase last

theorem sweepAt (r : Row α) (low last i : Nat) :
    (sweepRow r low last).slot i =
      if i < last ∧ i < r.length ∧ i ≠ low then r.slot i else none := by
  simp only [sweepRow,Row.erase,Row.resize]
  by_cases h : i = last
  · simp [h]
  · by_cases k : i = low
    · simp [k]
    · have bound : (i < last + 1) = (i < last) := propext (by omega)
      simp [h,k,bound]

#print axioms rowEq
#print axioms sweepAt

end Ghost.CacheCut
