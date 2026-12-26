import SiblingReplay

namespace Ghost.VMSiblings

open Ghost.VMFlow
open Ghost.VMStateful (Request Part Frame request walk play finish cannotPass ended entered outerBoundary playUnique)

variable {e : Env} {s : Machine} {w : World} {a b n m : Nat}
  {xs ys : List (Nat × Nat)} {tr other : Batch}

theorem head (ran : replay e n ((a,b)::xs) s w = some tr) :
    ∃ x f tail, walk e.p e.p.context.address false a s = some x ∧
      let d := request e.p e.target x.last
      d.Entered ∧ play d.child d.b d.ro b (startChild d w) = some f ∧
      replay e n xs (again d w f) (nextPeer d w f) = some tail := by
  obtain ⟨x,first,rest⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at rest
  split at rest
  · contradiction
  next ok =>
    obtain ⟨f,child,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨tail,later,_⟩ := Option.bind_eq_some_iff.mp rest
    simp at ok
    exact ⟨x,f,tail,first,entered ok.1.1,child,later⟩

theorem notTerminal (ran : replay e n ((a,b)::xs) s w = some tr)
    (stop : replay e m [] s w = some other) : False := by
  obtain ⟨x,_,_,site,ready,_,_⟩ := head ran
  obtain ⟨_,last,_⟩ := Option.map_eq_some_iff.mp stop
  obtain ⟨y,early,endEq⟩ := Option.bind_eq_some_iff.mp last
  have eq := Nat.le_antisymm (cannotPass early (ended endEq) site)
    (cannotPass site (outerBoundary ready) early)
  subst m
  obtain rfl := Option.some.inj (site.symm.trans early)
  have no : VMStateful.allowed (opcode e.p x.last) = false := by
    have found : opcode e.p x.last = VMCalls.opcode (request e.p e.target x.last).k := ready.found
    rcases ready.kind with k|k <;> rw [k] at found <;> rw [found] <;> rfl
  simp [finish,no] at endEq

theorem unique (ran : replay e n xs s w = some tr)
    (also : replay e m ys s w = some other) : n = m ∧ xs = ys ∧ tr = other := by
  induction xs generalizing ys tr other s w with
  | nil =>
    cases ys with
    | nil =>
      obtain ⟨f,first,rfl⟩ := Option.map_eq_some_iff.mp ran
      obtain ⟨g,last,rfl⟩ := Option.map_eq_some_iff.mp also
      obtain ⟨same,rfl⟩ := playUnique first last
      exact ⟨same,rfl,rfl⟩
    | cons c cs =>
      obtain ⟨_,_⟩ := c
      exact (notTerminal also ran).elim
  | cons c cs ih =>
    obtain ⟨i,j⟩ := c
    cases ys with
    | nil => exact (notTerminal ran also).elim
    | cons d ds =>
      obtain ⟨k,l⟩ := d
      obtain ⟨x,f,tail,left,good,one,later⟩ := head ran
      obtain ⟨y,g,tail',right,ok,two,later'⟩ := head also
      have same := Nat.le_antisymm (cannotPass right (outerBoundary ok) left)
        (cannotPass left (outerBoundary good) right)
      subst k
      obtain rfl := Option.some.inj (left.symm.trans right)
      obtain ⟨rfl,rfl⟩ := playUnique one two
      obtain ⟨rfl,rfl,_⟩ := ih later later'
      exact ⟨rfl,rfl,Option.some.inj (ran.symm.trans also)⟩

end Ghost.VMSiblings

#print axioms Ghost.VMSiblings.head
#print axioms Ghost.VMSiblings.notTerminal
#print axioms Ghost.VMSiblings.unique
