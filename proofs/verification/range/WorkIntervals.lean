import AuthenticWork

namespace Ghost.Range

variable {K : Hash} {n i j : Nat} {xs roots : List Node} {x y : Node}
  {p : Path} {out : Position}

theorem rootCount (range : Forest K (peaks n) xs roots) (fits : n < 2^64)
    (work : weight xs < capacity) (size : p.count < 2^64)
    (pass : verify K (commit K n roots) i x p = some out)
    (bind : Binds K (p.trace K i x) (bagFrames K n roots)) :
    i < n ∧ p.count = n := by
  obtain ⟨s,ready,cap,eq,_⟩ := (verification size).mp pass
  simp only [Path.trace,ready.here,Path.calls] at bind
  have b : Binds K (bagFrames K p.count (p.full K s x)) (bagFrames K n roots) :=
    fun a ha => bind a (List.mem_append.mpr (Or.inl ha))
  have left : weight (p.full K s x) < capacity := by rw [fullWeight]; exact cap
  have right : weight roots < capacity := by rw [(forestLayout range).2.2]; exact work
  have count := (openingCount size fits left right b eq).1
  have good := (exactShape ready).1
  exact ⟨by omega,count⟩

def Authenticated (K : Hash) (n : Nat) (xs roots : List Node)
    (i : Nat) (x : Node) (p : Path) (out : Position) :=
  p.count < 2^64 ∧ verify K (commit K n roots) i x p = some out ∧
    Binds K (p.trace K i x) (bagFrames K n roots) ∧ BoundTo K n xs roots i x p

theorem inclusion (range : Forest K (peaks n) xs roots) (fits : n < 2^64)
    (work : weight xs < capacity) (accept : Authenticated K n xs roots i x p out) :
    i < n ∧ xs[i]? = some x ∧ p.count = n ∧
    out.prior = weight (xs.take i) ∧ out.total = weight xs := by
  obtain ⟨width,ok,root,other⟩ := accept
  have inside := (rootCount range fits work width ok root).1
  exact ⟨inside,authenticPosition range fits work inside width ok other⟩

theorem weightMonotone (xs : List Node) (le : i ≤ j) :
    weight (xs.take i) ≤ weight (xs.take j) := by
  conv => rhs; rw [show j = i + (j-i) by omega,List.take_add,weightAppend]
  exact Nat.le_add_right _ _

theorem nextWeight (here : xs[i]? = some x) :
    weight (xs.take (i+1)) = weight (xs.take i) + x.work := by
  obtain ⟨pos,eq⟩ := List.getElem?_eq_some_iff.mp here
  rw [List.take_succ_eq_append_getElem pos,weightAppend,eq]
  simp [weight]

theorem disjointWork {p q : Path} {a b : Position}
    (range : Forest K (peaks n) xs roots) (fits : n < 2^64) (work : weight xs < capacity)
    (one : Authenticated K n xs roots i x p a) (two : Authenticated K n xs roots j y q b)
    (lt : i < j) :
    a.prior+x.work ≤ b.prior ∧ a.total = b.total := by
  obtain ⟨_,member,_,first,total⟩ := inclusion range fits work one
  obtain ⟨_,_,_,second,same⟩ := inclusion range fits work two
  rw [first,second,total,same,← nextWeight member]
  exact ⟨weightMonotone xs lt,rfl⟩

theorem onePoint {p q : Path} {a b : Position}
    (range : Forest K (peaks n) xs roots) (fits : n < 2^64) (work : weight xs < capacity)
    (one : Authenticated K n xs roots i x p a) (two : Authenticated K n xs roots j y q b)
    {point : Nat} (left : a.prior ≤ point ∧ point < a.prior+x.work)
    (right : b.prior ≤ point ∧ point < b.prior+y.work) :
    i = j ∧ x = y ∧ a = b := by
  have same : i = j := by
    have forward := disjointWork range fits work one two
    have back := disjointWork range fits work two one
    omega
  subst j
  obtain ⟨_,u,_,a1,a2⟩ := inclusion range fits work one
  obtain ⟨_,v,_,b1,b2⟩ := inclusion range fits work two
  have eq := Option.some.inj (u.symm.trans v)
  refine ⟨rfl,eq,?_⟩
  cases a
  cases b
  simp only at a1 a2 b1 b2
  rw [a1,a2,b1,b2]

end Ghost.Range

#print axioms Ghost.Range.rootCount
#print axioms Ghost.Range.inclusion
#print axioms Ghost.Range.weightMonotone
#print axioms Ghost.Range.nextWeight
#print axioms Ghost.Range.disjointWork
#print axioms Ghost.Range.onePoint
