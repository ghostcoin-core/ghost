import TotalRead

namespace Ghost.TotalWords

theorem addFailed (s : Store) (i : Limb) (v : Counter) :
    addTotal s i v = none ↔ limit ≤ read s i + value v := by
  simp only [addTotal, read, carryOut]
  split <;> simp_all

theorem subFailed (s : Store) (i : Limb) (v : Counter) :
    subTotal s i v = none ↔ read s i < value v := by
  simp only [subTotal, read, compareGt]
  split <;> simp_all

theorem addOk (s : Store) (i : Limb) (v : Counter) (a : Account)
    (ok : addTotal s i v = some a) :
    read (some a) i = read s i + value v ∧
    a.nonce = max 1 (atAccount s).nonce ∧
    ∀ k, k ≠ slot i → a.cells k = (atAccount s).cells k := by
  have fits : read s i + value v < limit :=
    Nat.lt_of_not_le (fun h => by
      have no := (addFailed s i v).mpr h
      rw [ok] at no
      cases no)
  unfold read at fits
  simp only [addTotal, carryOut, if_neg (Nat.not_le_of_lt fits)] at ok
  cases ok
  exact ⟨(exactWrite _ _ _).trans (sumFits (load s (slot i)) v fits).2,
    activateNonce s, fun k h => by simp only [write, if_neg h, activateCells]⟩

theorem subOk (s : Store) (i : Limb) (v : Counter) (a : Account)
    (ok : subTotal s i v = some a) :
    read (some a) i + value v = read s i ∧
    a.nonce = (atAccount s).nonce ∧
    ∀ k, k ≠ slot i → a.cells k = (atAccount s).cells k := by
  have fits : value v ≤ read s i :=
    Nat.le_of_not_lt (fun h => by
      have no := (subFailed s i v).mpr h
      rw [ok] at no
      cases no)
  unfold read at fits
  simp only [subTotal, compareGt, if_neg (Nat.not_lt.mpr fits)] at ok
  cases ok
  refine ⟨?_, rfl, fun k h => by simp only [write, if_neg h]⟩
  rw [exactWrite, difference _ _ fits]
  exact Nat.sub_add_cancel fits

theorem otherRead (s : Store) (i j : Limb) (a : Account)
    (keep : ∀ k, k ≠ slot i → a.cells k = (atAccount s).cells k)
    (h : j ≠ i) : read (some a) j = read s j := by
  have ne : slot j ≠ slot i := fun eq => h ((slotEq j i).mp eq)
  change value (set32 (a.cells (slot j))) = _
  rw [keep _ ne]
  rfl

#print axioms addFailed
#print axioms subFailed
#print axioms addOk
#print axioms subOk
#print axioms otherRead

end Ghost.TotalWords
