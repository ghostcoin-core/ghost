import WorkIntervals

namespace Ghost.Range

theorem perfectExists (K : Hash) {xs : List Node} {h : Nat} (len : xs.length = 2^h) :
    ∃ top, Perfect K h xs top := by
  induction h generalizing xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have empty : xs = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj len)
      subst xs
      exact ⟨x,.one x⟩
  | succ h ih =>
    rw [Nat.two_pow_succ] at len
    obtain ⟨a,l⟩ := ih (xs := xs.take (2^h)) (by rw [List.length_take]; omega)
    obtain ⟨b,r⟩ := ih (xs := xs.drop (2^h)) (by rw [List.length_drop]; omega)
    have both := Perfect.join l r
    rw [List.take_append_drop] at both
    exact ⟨_,both⟩

theorem forestExists (K : Hash) {xs : List Node} {hs : List Nat} (len : xs.length = size hs) :
    ∃ roots, Forest K hs xs roots := by
  induction hs generalizing xs with
  | nil =>
    have empty : xs = [] := List.eq_nil_of_length_eq_zero len
    subst xs
    exact ⟨[],.nil⟩
  | cons h hs ih =>
    rw [size] at len
    obtain ⟨top,first⟩ := perfectExists K (h := h) (xs := xs.take (2^h))
      (by rw [List.length_take]; omega)
    obtain ⟨roots,rest⟩ := ih (xs := xs.drop (2^h)) (by rw [List.length_drop]; omega)
    have all := Forest.cons first rest
    rw [List.take_append_drop] at all
    exact ⟨_,all⟩

theorem rangeExists (K : Hash) (xs : List Node) (len : xs.length < 2^64)
    (work : weight xs < capacity) :
    ∃ roots, Forest K (peaks xs.length) xs roots ∧
      ∀ i < xs.length, ∃ x p, xs[i]? = some x ∧ p.count = xs.length ∧
        verify K (commit K xs.length roots) i x p = some (expected xs i) := by
  obtain ⟨roots,range⟩ := forestExists K (totalLeaves len).symm
  exact ⟨roots,range,fun _ inside => positionExists range len work inside⟩

theorem pointExists (xs : List Node) (point : Nat) (lt : point < weight xs) :
    ∃ i x, xs[i]? = some x ∧ weight (xs.take i) ≤ point ∧
    point < weight (xs.take i)+x.work := by
  induction xs generalizing point with
  | nil => exact False.elim (Nat.not_lt_zero point lt)
  | cons x xs ih =>
    rw [weightCons] at lt
    by_cases small : point < x.work
    · exact ⟨0,x,rfl,Nat.zero_le _,by simpa [weight] using small⟩
    obtain ⟨i,y,pos,a,b⟩ := ih (point-x.work) (by omega)
    refine ⟨i+1,y,pos,?_⟩
    rw [List.take_succ_cons,weightCons]
    omega

theorem verifiedPoint {K : Hash} {n : Nat} {xs roots : List Node}
    (range : Forest K (peaks n) xs roots) (fits : n < 2^64) (work : weight xs < capacity)
    {point : Nat} (lt : point < weight xs) :
    ∃ i x p pos, verify K (commit K n roots) i x p = some pos ∧
      xs[i]? = some x ∧ pos.prior ≤ point ∧ point < pos.prior + x.work := by
  obtain ⟨i,x,loc,a,b⟩ := pointExists xs point lt
  have inside := (List.getElem?_eq_some_iff.mp loc).choose
  rw [(forestLayout range).1,totalLeaves fits] at inside
  obtain ⟨y,p,same,_,ok⟩ := positionExists range fits work inside
  have eq := Option.some.inj (loc.symm.trans same)
  subst y
  exact ⟨i,x,p,_,ok,loc,a,b⟩

end Ghost.Range

#print axioms Ghost.Range.perfectExists
#print axioms Ghost.Range.forestExists
#print axioms Ghost.Range.rangeExists
#print axioms Ghost.Range.pointExists
#print axioms Ghost.Range.verifiedPoint
