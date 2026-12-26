import StatefulJournal

namespace Ghost.VMStateful

open Ghost.VMFlow

structure Cuts where
  parent : Nat
  inner : Nat
  rest : Nat
  deriving DecidableEq, Repr

structure Run where
  first : Part
  middle : Frame
  last : Frame

-- Neither a child output nor an observed state is an input to replay.
-- The three cut lengths are checked witnesses for the locations of the
-- invocation and the two terminating instructions.
def request (p : Program) (storage : TargetState) (s : Machine) : Request :=
  ⟨p,s,if opcode p s = 250 then .static else .call,storage⟩

def replay (p : Program) (storage : TargetState) (budget : Nat) (cuts : Cuts) : Option Run := do
  let early ← walk p p.context.address false cuts.parent (start p budget)
  let d := request p storage early.last
  if !d.runnable then none else
    let child ← play d.child d.b d.ro cuts.inner d.initial
    let tail ← play p d.a false cuts.rest (resume d child)
    some ⟨early,child,tail⟩

def count (tr : Run) : Cuts :=
  ⟨tr.first.events.length,tr.middle.events.length-1,tr.last.events.length-1⟩

def parentEvents (p : Program) (tr : Run) :=
  tr.first.events ++ event p tr.first.last :: tr.last.events

def totalCosts (d : Request) (tr : Run) :=
  tr.first.costs ++ VMCalls.net d.site :: (tr.middle.costs ++ tr.last.costs)

structure Checked (d : Request) (budget : Nat) (tr : Run) : Prop where
  cut : tr.first.last = d.s
  early : Walked d.p d.a budget (start d.p budget) tr.first
  route : d.Entered
  executed : ∃ n, play d.child d.b d.ro n d.initial = some tr.middle
  child : ChildDone d budget tr.middle
  later : Played d.p d.a budget false (resume d tr.middle) tr.last
  site : Location d.p (event d.p d.s)

variable {p : Program} {storage : TargetState} {budget : Nat} {cuts : Cuts} {tr : Run}

theorem replayed (profile : Profile p) (small : budget < 2^63)
    (ran : replay p storage budget cuts = some tr) :
    Checked (request p storage tr.first.last) budget tr ∧ count tr = cuts := by
  obtain ⟨early,first,rest⟩ := Option.bind_eq_some_iff.mp ran
  let d := request p storage early.last
  obtain ⟨head,hsize⟩ := walked profile (beginFrame p budget small) first
  dsimp only at rest
  split at rest
  · contradiction
  next checked =>
    have run : d.Entered := entered (by simpa using checked)
    obtain ⟨child,second,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨tail,third,endEq⟩ := Option.bind_eq_some_iff.mp rest
    cases endEq
    obtain ⟨mid,msize⟩ := played run.profile (startChild head.valid run) second
    obtain ⟨last,lsize⟩ := played profile (resumeReady profile head.valid run mid).1 third
    exact ⟨⟨rfl,head,run,⟨_,second⟩,mid,last,location profile.width head.valid⟩,
      by simp [count,hsize,msize,lsize]⟩

def boundary (p : Program) (ro : Bool) (s : Machine) : Bool :=
  !allowed (opcode p s) || denied ro p s || match step p s with
    | .halt _ => true
    | .next _ => false

theorem cannotPass {a n m : Nat} {ro : Bool} {s : Machine} {x y : Part}
    (first : walk p a ro n s = some x) (last : boundary p ro x.last)
    (other : walk p a ro m s = some y) : m ≤ n := by
  induction n generalizing s m x y with
  | zero =>
    cases first
    cases m with
    | zero => exact Nat.le_refl _
    | succ m =>
      simp only [walk] at other
      split at other
      · contradiction
      next allowed =>
        split at other
        · contradiction
        next _ step =>
          simp [boundary,step,allowed] at last
  | succ n ih =>
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      simp only [walk] at first other
      split at first
      · contradiction
      next allowed =>
        rw [if_neg allowed] at other
        split at first
        · contradiction
        next t step =>
          rw [step] at other
          obtain ⟨tail,rest,rfl⟩ := Option.map_eq_some_iff.mp first
          obtain ⟨tail',rest',_⟩ := Option.map_eq_some_iff.mp other
          exact Nat.succ_le_succ (ih rest last rest')

theorem ended {a : Nat} {ro : Bool} {x : Part} {f : Frame} (last : finish p a ro x = some f) :
    boundary p ro x.last := by
  simp only [finish] at last
  split at last
  · contradiction
  split at last
  · next h stop => simp [boundary,stop]
  · split at last
    · next denied => simp [boundary,denied]
    · contradiction

theorem playUnique {a n m : Nat} {ro : Bool} {s : Machine} {f g : Frame}
    (first : play p a ro n s = some f) (second : play p a ro m s = some g) : n = m ∧ f = g := by
  obtain ⟨x,early,stop⟩ := Option.bind_eq_some_iff.mp first
  obtain ⟨y,early',stop'⟩ := Option.bind_eq_some_iff.mp second
  have eq := Nat.le_antisymm (cannotPass early' (ended stop') early) (cannotPass early (ended stop) early')
  subst m
  exact ⟨rfl,Option.some.inj (first.symm.trans second)⟩

theorem outerBoundary {d : Request} (run : d.Entered) : boundary d.p false d.s := by
  have found := run.found
  rcases run.kind with same|same <;> rw [same] at found <;>
    simp only [boundary,found] <;> rfl

theorem replayUnique {other : Run} {witness : Cuts}
    (ran : replay p storage budget cuts = some tr)
    (also : replay p storage budget witness = some other) : cuts = witness ∧ tr = other := by
  obtain ⟨x,one,rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨y,two,rest'⟩ := Option.bind_eq_some_iff.mp also
  dsimp only at rest rest'
  split at rest
  · contradiction
  next checked =>
    split at rest'
    · contradiction
    next checked' =>
      have left : (request p storage x.last).Entered := entered (by simpa using checked)
      have right : (request p storage y.last).Entered := entered (by simpa using checked')
      have eq := Nat.le_antisymm (cannotPass two (outerBoundary right) one)
        (cannotPass one (outerBoundary left) two)
      rw [eq] at one
      obtain rfl := Option.some.inj (one.symm.trans two)
      obtain ⟨f,mid,endEq⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨g,mid',endEq'⟩ := Option.bind_eq_some_iff.mp rest'
      obtain ⟨eq',rfl⟩ := playUnique mid mid'
      obtain ⟨tail,last,_⟩ := Option.bind_eq_some_iff.mp endEq
      obtain ⟨tail',last',_⟩ := Option.bind_eq_some_iff.mp endEq'
      have eq'' := (playUnique last last').1
      have same : cuts = witness := by
        cases cuts; cases witness
        exact Cuts.mk.injEq _ _ _ _ _ _ |>.mpr ⟨eq,eq',eq''⟩
      subst witness
      exact ⟨rfl,Option.some.inj (ran.symm.trans also)⟩

end Ghost.VMStateful

#print axioms Ghost.VMStateful.replayed
#print axioms Ghost.VMStateful.cannotPass
#print axioms Ghost.VMStateful.ended
#print axioms Ghost.VMStateful.playUnique
#print axioms Ghost.VMStateful.outerBoundary
#print axioms Ghost.VMStateful.replayUnique
