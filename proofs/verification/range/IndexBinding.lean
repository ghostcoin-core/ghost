import VerifyRange

namespace Ghost.Range

def Path.trace (p : Path) (K : Hash) (i : Nat) (x : Node) :=
  match locate (peaks p.count) i with
  | none => []
  | some s => p.calls K s x

variable {p q : Path} {K : Hash} {s t : Slot} {root : Digest}
  {x y : Node} {i : Nat} {a b : Position}

theorem inserted {xs ys us vs : List Node} (length : xs.length = us.length)
    (eq : xs ++ x::ys = us ++ y::vs) : x = y ∧ xs++ys = us++vs := by
  obtain ⟨before,after⟩ := List.append_inj eq length
  obtain ⟨peak,others⟩ := List.cons.inj after
  exact ⟨peak,by rw [before,others]⟩

theorem sameRange (one : Ready i p s) (two : Ready i q t)
    (left : p.total x < capacity) (right : q.total y < capacity)
    (bind : Binds K (p.calls K s x) (q.calls K t y))
    (eq : commit K p.count (p.full K s x) = commit K q.count (q.full K t y)) :
    s = t ∧ p = q ∧ x = y := by
  obtain ⟨top,path⟩ := joint bind
  have h := openingCount one.width two.width
    (by rw [fullWeight]; exact left) (by rw [fullWeight]; exact right) top eq
  obtain ⟨count,peaksEq⟩ := h
  have sameSlot : s = t := by
    have same := one.here
    rw [count,two.here] at same
    exact Option.some.inj same.symm
  subst t
  have full := peaksEq (by rw [fullCount one,fullCount two,count])
  have len := (parts one).1.trans (parts two).1.symm
  obtain ⟨merged,others⟩ := inserted len full
  rw [whole,whole] at others
  obtain ⟨node,route⟩ := sameLeaf (one.shape.1.trans two.shape.1.symm)
    (boundedPeak p K s x left) (boundedPeak q K s y right) path merged
  refine ⟨rfl,?_,node⟩
  cases p
  cases q
  simp only at count route others
  rw [count,route,others]

theorem pathBinding (lp : p.count < 2^64) (lq : q.count < 2^64)
    (one : verify K root i x p = some a) (two : verify K root i y q = some b)
    (bind : Binds K (p.trace K i x) (q.trace K i y)) :
    x = y ∧ p = q ∧ a = b := by
  obtain ⟨u,accept,small,eq,_⟩ := (verification lp).mp one
  obtain ⟨v,valid,cap,other,_⟩ := (verification lq).mp two
  simp only [Path.trace,accept.here,valid.here] at bind
  obtain ⟨_,rfl,rfl⟩ := sameRange accept valid small cap bind (eq.trans other.symm)
  exact ⟨rfl,rfl,Option.some.inj (one.symm.trans two)⟩

theorem headerAtIndex {h j : Digest} {w v : Nat}
    (lp : p.count < 2^64) (lq : q.count < 2^64)
    (one : verify K root i (leaf K h w) p = some a)
    (two : verify K root i (leaf K j v) q = some b)
    (bind : Binds K (leafInput h w :: p.trace K i (leaf K h w))
      (leafInput j v :: q.trace K i (leaf K j v))) :
    h = j ∧ w = v ∧ p = q ∧ a = b := by
  obtain ⟨first,calls⟩ := headBind bind
  obtain ⟨same,path,output⟩ := pathBinding lp lq one two calls
  have left := withinTotal lp one
  have right := withinTotal lq two
  simp only [leaf] at left right
  obtain ⟨id,work⟩ := recoverLeaf (by omega) (by omega) first same
  exact ⟨id,work,path,output⟩

end Ghost.Range

#print axioms Ghost.Range.inserted
#print axioms Ghost.Range.sameRange
#print axioms Ghost.Range.pathBinding
#print axioms Ghost.Range.headerAtIndex
