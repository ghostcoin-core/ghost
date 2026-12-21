import RangeForest

namespace Ghost.Range

def expected (xs : List Node) (i : Nat) : Position := ⟨weight (xs.take i),weight xs⟩

variable {K : Hash} {xs roots : List Node} {n i : Nat}

theorem positionExists (range : Forest K (peaks n) xs roots)
    (fits : n < 2^64) (work : weight xs < capacity) (inside : i < n) :
    ∃ x p, xs[i]? = some x ∧ p.count = n ∧
      verify K (commit K n roots) i x p = some (expected xs i) := by
  obtain ⟨s,whereAt⟩ := (locateExact fits).mpr inside
  obtain ⟨shape,off,limit⟩ := found whereAt
  have total := forestLayout range
  rw [shape] at range
  obtain ⟨pre,mid,post,l,m,r,items,peaksEq,left,peak,right⟩ := splitForest range
  obtain ⟨len,first,prior⟩ := forestLayout left
  obtain ⟨_,last,_⟩ := forestLayout right
  obtain ⟨x,path,here,depth,top,partialWork⟩ := leafPath peak s.offset
  rw [Nat.mod_eq_of_lt limit] at here partialWork
  have loc : i = pre.length + s.offset := off.trans (by rw [len])
  obtain ⟨member,before⟩ := inTree (before := pre) (after := post) here
  rw [← items,← loc] at member before
  let p : Path := ⟨n,path,l++r⟩
  have start : p.start s = l := by
    change (l++r).take s.left.length = l
    rw [← first,List.take_left]
  have rest : p.rest s = r := by
    change (l++r).drop s.left.length = r
    rw [← first,List.drop_left]
  have good : Ready i p s := by
    refine ⟨fits,whereAt,depth,?_⟩
    change (l++r).length = (peaks n).length - 1
    rw [shape,List.length_append,List.length_append,List.length_cons]
    omega
  have rebuilt : p.full K s x = roots := by
    rw [Path.full,start,rest,peaksEq]
    exact congrArg (fun t => l ++ t::r) top
  have weightEq : p.total x = weight xs := by
    rw [← fullWeight p K s,rebuilt,total.2.2]
  have previous : p.before s = weight (xs.take i) := by
    rw [Path.before,start,prior,before,Nat.add_comm]
    exact congrArg (weight pre + ·) partialWork
  exact ⟨x,p,member,rfl,(verification (p := p) fits).mpr
    ⟨s,good,by rw [weightEq]; exact work,by rw [rebuilt],
      by rw [expected,weightEq,previous]⟩⟩

-- Bind only to representations that actually verify for this reference
-- commitment. No assumption about unrelated inputs is required.
def BoundTo (K : Hash) (n : Nat) (xs roots : List Node) (i : Nat) (x : Node) (p : Path) :=
  ∀ y (q : Path), xs[i]? = some y → q.count = n →
    verify K (commit K n roots) i y q = some (expected xs i) →
    Binds K (p.trace K i x) (q.trace K i y)

theorem authenticPosition (range : Forest K (peaks n) xs roots)
    (fits : n < 2^64) (work : weight xs < capacity) (inside : i < n)
    {p : Path} {x : Node} {out : Position} (size : p.count < 2^64)
    (pass : verify K (commit K n roots) i x p = some out)
    (bind : BoundTo K n xs roots i x p) :
    xs[i]? = some x ∧ p.count = n ∧ out.prior = weight (xs.take i) ∧ out.total = weight xs := by
  obtain ⟨y,q,actual,count,ok⟩ := positionExists range fits work inside
  have small : q.count < 2^64 := by rw [count]; exact fits
  obtain ⟨rfl,rfl,rfl⟩ := pathBinding size small pass ok (bind y q actual count ok)
  exact ⟨actual,count,rfl,rfl⟩

end Ghost.Range

#print axioms Ghost.Range.positionExists
#print axioms Ghost.Range.authenticPosition
