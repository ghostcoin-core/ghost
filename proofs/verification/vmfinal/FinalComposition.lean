import FinalContinuity
import FinalTrials

namespace Ghost.VMFinal

open Ghost.StateFinal (Backend)
open Ghost.VMSiblings (Batch)

variable {p : Layout} {s : Cursor} {db : Accounts} {xs ys : List Message}
  {left right : List Item}

theorem consecutive (a : many p s xs = some left)
    (b : many p (last p s left) ys = some right) :
    many p s (xs ++ ys) = some (left ++ right) := by
  induction xs generalizing s left with
  | nil =>
    obtain rfl := Option.some.inj a
    exact b
  | cons x rest ih =>
    obtain ⟨tr,ok,restOk⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨tail,more,val⟩ := Option.bind_eq_some_iff.mp restOk
    have eq : (⟨s,x,tr⟩ : Item) :: tail = left := Option.some.inj val
    subst left
    have next := ih more b
    rw [List.cons_append,many,ok]
    simp [next]

theorem reportAppend (source : Backend) (p : Layout) (db : Accounts) (left right : List Item) :
    reports source p db (left ++ right) =
    reports source p db left ++ reports source p (storeAll source p db left) right := by
  induction left generalizing db with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append,reports,ih]
    rfl

theorem splitAt (accepted : many p s (xs ++ ys) = some left) :
    ∃ early late, left = early ++ late ∧ many p s xs = some early ∧
      many p (last p s early) ys = some late := by
  induction xs generalizing s left with
  | nil => exact ⟨[],left,rfl,rfl,accepted⟩
  | cons x rest ih =>
    obtain ⟨tr,first,next⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨tail,more,val⟩ := Option.bind_eq_some_iff.mp next
    have eq : (⟨s,x,tr⟩ : Item) :: tail = left := Option.some.inj val
    obtain ⟨early,late,rfl,one,two⟩ := ih more
    exact ⟨⟨s,x,tr⟩ :: early,late,eq.symm,by simp [many,first,one],two⟩

-- Only the real inputs and the selected checkpoint policy are retained.
-- Neither the length nor positions of the execution witnesses are fixed.
def input (x : Message) := (x.data,x.access,x.limit,x.cap,x.tip,x.boundary)

theorem uniqueSteps {x y : Message} {u v : Batch} (same : input x = input y)
    (one : evaluate p s x = some u) (two : evaluate p s y = some v) : x = y ∧ u = v := by
  obtain ⟨d,a,g,c,t,cuts,stop,h⟩ := x
  obtain ⟨d',a',g',c',t',cuts',stop',h'⟩ := y
  simp only [input,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := same
  unfold evaluate at one two
  dsimp only at one two
  split at one <;> try contradiction
  split at two <;> try contradiction
  obtain ⟨rfl,rfl,rfl⟩ := VMSiblings.unique one two
  exact ⟨rfl,rfl⟩

theorem unique (same : xs.map input = ys.map input)
    (one : many p s xs = some left) (two : many p s ys = some right) :
    xs = ys ∧ left = right := by
  induction xs generalizing s ys left right with
  | nil =>
    have eq : ys = [] := List.map_eq_nil_iff.mp same.symm
    subst ys
    exact ⟨rfl,Option.some.inj (one.symm.trans two)⟩
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.cons.inj same
      obtain ⟨u,first,more⟩ := Option.bind_eq_some_iff.mp one
      obtain ⟨v,second,rest⟩ := Option.bind_eq_some_iff.mp two
      obtain ⟨rfl,rfl⟩ := uniqueSteps head first second
      obtain ⟨a,ea,_⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨b,eb,_⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨rfl,_⟩ := ih tail ea eb
      exact ⟨rfl,Option.some.inj (one.symm.trans two)⟩

end Ghost.VMFinal

#print axioms Ghost.VMFinal.consecutive
#print axioms Ghost.VMFinal.reportAppend
#print axioms Ghost.VMFinal.splitAt
#print axioms Ghost.VMFinal.uniqueSteps
#print axioms Ghost.VMFinal.unique
