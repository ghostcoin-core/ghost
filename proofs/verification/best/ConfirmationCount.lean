import WorkChoice

namespace Ghost.Best

-- This function starts with a held hash. An absent map entry already
-- returns None in the client. The tip has one confirmation.
def confirms (s : Store) (a : Path) (x : Id) : Option Nat :=
  if lookup s a (s.number x) = some x then some (height s a - s.number x + 1) else none

variable {s : Store} {a b : Path} {i x n y : Nat}

theorem confirmsIff (link : Linked s a) :
    confirms s a x = some n ↔ x ∈ a ∧ n = height s a - s.number x + 1 := by
  simp only [confirms, indexed link, true_and]
  split
  · simp_all [eq_comm]
  · simp_all

theorem noConfirmation (link : Linked s a) : confirms s a x = none ↔ x ∉ a := by
  simp only [confirms,indexed link,true_and]
  split <;> simp_all

theorem confirmationAt (link : Linked s a) (loc : a[i]? = some x) :
    confirms s a x = some (a.length-i) := by
  rw [confirms,if_pos (recorded link loc),link.number loc,height]
  have lt := inList loc
  congr 1
  omega

theorem tipHasOne (link : Linked s a) (tip : a.getLast? = some x) :
    confirms s a x = some 1 := by
  rw [List.getLast?_eq_getElem?] at tip
  rw [confirmationAt link tip]
  have pos := anchored link
  congr 1
  omega

theorem countRange (link : Linked s a) (yes : confirms s a x = some n) :
    0 < n ∧ n ≤ a.length := by
  obtain ⟨mem,eq⟩ := (confirmsIff link).mp yes
  obtain ⟨i,loc⟩ := List.mem_iff_getElem?.mp mem
  have lt := inList loc
  rw [height,link.number loc] at eq
  omega

theorem noOtherAtHeight (link : Linked s a) (same : s.number x = s.number y)
    (neq : x ≠ y) (yes : confirms s a x = some n) : confirms s a y = none := by
  apply (noConfirmation link).mpr
  intro mem
  have one := (indexed link).mpr ⟨same,((confirmsIff link).mp yes).1⟩
  have two := (indexed link).mpr ⟨rfl,mem⟩
  exact neq (Option.some.inj (one.symm.trans two))

theorem afterSwitch (left : Linked s a) (right : Linked s b) (loc : a[i]? = some x) :
    confirms s b x =
      if i < (replacement s a b).keep then some (b.length-i) else none := by
  split
  · rename_i ok
    exact confirmationAt right ((retainedIndex left right ok).symm.trans loc)
  · exact (noConfirmation right).mpr (orphaned left right loc (by omega))

theorem afterAdmit (link : Linked s a) (next : Child s b y) (loc : a[i]? = some x) :
    confirms s (admit s a b y).active x =
      if s.work y ≤ score s a then some (a.length-i)
      else if i < (replacement s a (b++[y])).keep then some (b.length+1-i) else none := by
  rw [winner link next]
  by_cases stay : s.work y ≤ score s a
  · rw [if_pos stay,if_neg (Nat.not_lt.mpr stay),confirmationAt link loc]
  · rw [if_neg stay,if_pos (Nat.lt_of_not_ge stay),afterSwitch link (connected next) loc,
      List.length_append,List.length_singleton]

theorem newOnBest (link : Linked s a) (next : Child s b y) (fresh : y ∉ a) :
    confirms s (admit s a b y).active y =
    if score s a < s.work y then some 1 else none := by
  rw [winner link next]
  split
  · exact tipHasOne (connected next) (by rw [List.getLast?_append]; rfl)
  · exact (noConfirmation link).mpr fresh

end Ghost.Best

#print axioms Ghost.Best.confirmsIff
#print axioms Ghost.Best.noConfirmation
#print axioms Ghost.Best.confirmationAt
#print axioms Ghost.Best.tipHasOne
#print axioms Ghost.Best.countRange
#print axioms Ghost.Best.noOtherAtHeight
#print axioms Ghost.Best.afterSwitch
#print axioms Ghost.Best.afterAdmit
#print axioms Ghost.Best.newOnBest
