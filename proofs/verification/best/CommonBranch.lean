import BranchWalk

namespace Ghost.Best

variable {s : Store} {a b : Path} {i x : Nat}

theorem lastNumber (link : Linked s a) (last : a.getLast? = some x) :
    s.number x = height s a := by
  rw [List.getLast?_eq_getElem?] at last
  exact link.number last

theorem sameLast (left : Linked s a) (right : Linked s b)
    (eq : a.getLast? = b.getLast?) : a = b := by
  obtain ⟨x,atTip,_⟩ := tipCell left
  rw [List.getLast?_eq_getElem?,List.getLast?_eq_getElem?,atTip] at eq
  have lt := anchored left
  have gt := anchored right
  have same := singleHeight left right atTip eq.symm
  have loc : b[a.length-1]? = some x := by rw [same,eq]
  have portion := sharedPast left right atTip loc
  rw [List.take_of_length_le (by omega : a.length ≤ _),
    List.take_of_length_le (by omega : b.length ≤ _)] at portion
  exact portion

theorem appendHead (a : Path) (x : Id) : (a++[x])[a.length]? = some x := by
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem linkedChild (link : Linked s b) (parent : b.getLast? = some (s.parent x))
    (succ : s.number x = height s b + 1) : Linked s (b++[x]) := by
  have lt := anchored link
  refine ⟨by rw [List.getElem?_append_left lt,link.base],?_,?_⟩
  · intro i y mem
    by_cases before : i < b.length
    · rw [List.getElem?_append_left before] at mem
      exact link.number mem
    · have l := inList mem
      rw [List.length_append,List.length_singleton] at l
      have eq : i = b.length := by omega
      rw [eq,appendHead] at mem
      have id := Option.some.inj mem
      rw [← id,succ,height]
      omega
  · intro i y mem
    have l := inList mem
    rw [List.length_append,List.length_singleton] at l
    rw [List.getElem?_append_left (by omega : i < b.length)]
    by_cases before : i+1 < b.length
    · rw [List.getElem?_append_left before] at mem
      exact link.parent mem
    · have eq : i+1 = b.length := by omega
      rw [eq,appendHead] at mem
      rw [List.getLast?_eq_getElem?,show b.length-1 = i by omega] at parent
      rw [← Option.some.inj mem]
      exact parent

theorem retainedIndex (left : Linked s a) (right : Linked s b)
    (ok : i < (replacement s a b).keep) : a[i]? = b[i]? := by
  have eq := congrArg (fun path => path[i]?) (replaceResult left right).common
  simpa only [List.getElem?_take,if_pos ok] using eq

theorem orphaned (left : Linked s a) (right : Linked s b)
    (old : a[i]? = some x) (above : (replacement s a b).keep ≤ i) : x ∉ b := by
  intro mem
  obtain ⟨j,new⟩ := List.mem_iff_getElem?.mp mem
  have eq := singleHeight left right old new
  subst j
  have bound := inList new
  exact (replaceResult left right).changed i above (by omega) (old.trans new.symm)

theorem keptExactly (left : Linked s a) (right : Linked s b)
    (old : a[i]? = some x) : x ∈ b ↔ i < (replacement s a b).keep := by
  constructor
  · exact fun member => Nat.lt_of_not_le fun ge => orphaned left right old ge member
  · intro lt
    exact List.mem_iff_getElem?.mpr ⟨i,(retainedIndex left right lt).symm.trans old⟩

theorem distances (left : Linked s a) (right : Linked s b) :
    let c := replacement s a b
    let meetHeight := s.start + (c.keep-1)
    height s a - meetHeight = a.length - c.keep ∧
    height s b - meetHeight = c.newest.length ∧
    a.length - (height s a - meetHeight) = c.keep := by
  have cuts := exactCut left right
  simp only [height] at *
  omega

end Ghost.Best

#print axioms Ghost.Best.lastNumber
#print axioms Ghost.Best.sameLast
#print axioms Ghost.Best.appendHead
#print axioms Ghost.Best.linkedChild
#print axioms Ghost.Best.retainedIndex
#print axioms Ghost.Best.orphaned
#print axioms Ghost.Best.keptExactly
#print axioms Ghost.Best.distances
