import SharedFrame

namespace Ghost.VMShared

open Ghost.VMFlow
open Ghost.VMStateful (Request Profile Frame Played Cuts Run Walked walk play walked played
  count boundary cannotPass playUnique parentEvents totalCosts)

-- Peer storage is deliberately absent from the interpreter inputs.
-- The cuts witness execution length and never supply a status or result.
def request (p : Program) (s : Machine) : Request :=
  ⟨p,s,if opcode p s = VMCalls.opcode .delegate then .delegate else .callCode,⟨[],[]⟩⟩

def replay (p : Program) (budget : Nat) (cuts : Cuts) : Option Run := do
  let early ← walk p p.context.address false cuts.parent (start p budget)
  let d := request p early.last
  if !(runnable d) then none else
    let nested ← play (child d) d.a false cuts.inner (entry d)
    let tail ← play p d.a false cuts.rest (resume d nested)
    some ⟨early,nested,tail⟩

structure Checked (d : Request) (budget : Nat) (tr : Run) : Prop where
  cut : tr.first.last = d.s
  early : Walked d.p d.a budget (start d.p budget) tr.first
  route : Entered d
  executed : ∃ n, play (child d) d.a false n (entry d) = some tr.middle
  child : ChildDone d budget tr.middle
  later : Played d.p d.a budget false (resume d tr.middle) tr.last
  site : Location d.p (event d.p d.s)

variable {p : Program} {budget : Nat} {cuts : Cuts} {tr : Run}

theorem replayed (profile : Profile p) (small : budget < 2^63)
    (ran : replay p budget cuts = some tr) :
    Checked (request p tr.first.last) budget tr ∧ count tr = cuts := by
  obtain ⟨early,first,rest⟩ := Option.bind_eq_some_iff.mp ran
  let d := request p early.last
  obtain ⟨head,hsize⟩ := walked profile (beginFrame p budget small) first
  dsimp only at rest
  split at rest
  · contradiction
  next checked =>
    have run : Entered d := entered (by simpa using checked)
    obtain ⟨child,second,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨tail,third,endEq⟩ := Option.bind_eq_some_iff.mp rest
    cases endEq
    obtain ⟨mid,msize⟩ := played run.profile (startChild head.valid run) second
    obtain ⟨last,lsize⟩ := played profile (resumeReady profile head.valid run mid).1 third
    exact ⟨⟨rfl,head,run,⟨_,second⟩,mid,last,location profile.width head.valid⟩,
      by simp [count,hsize,msize,lsize]⟩

theorem outerBoundary {d : Request} (run : Entered d) : boundary d.p false d.s := by
  have found := run.found
  rcases run.kind with same|same <;> rw [same] at found <;>
    simp only [boundary,found] <;> rfl

theorem replayUnique {other : Run} {witness : Cuts}
    (ran : replay p budget cuts = some tr)
    (also : replay p budget witness = some other) : cuts = witness ∧ tr = other := by
  obtain ⟨x,one,rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨y,two,rest'⟩ := Option.bind_eq_some_iff.mp also
  dsimp only at rest rest'
  split at rest
  · contradiction
  next checked =>
    split at rest'
    · contradiction
    next checked' =>
      have left : Entered (request p x.last) := entered (by simpa using checked)
      have right : Entered (request p y.last) := entered (by simpa using checked')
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

variable {d : Request}

theorem prior (checked : Checked d budget tr) : Valid d.p budget d.s := by
  rw [← checked.cut]
  exact checked.early.valid

theorem callDebit (checked : Checked d budget tr) :
    (resume d tr.middle).gas + tr.middle.costs.sum + VMCalls.net d.site = d.s.gas ∧
    (resume d tr.middle).gas + 100 ≤ d.s.gas :=
  (childDebit (prior checked) checked.route checked.child).2

theorem charge (checked : Checked d budget tr) :
    (totalCosts d tr).length = (parentEvents d.p tr).length + tr.middle.events.length ∧
    (totalCosts d tr).sum + (usage tr.last.halt).left = budget := by
  have first : tr.first.costs.sum + tr.first.last.gas = budget := checked.early.charged
  rw [checked.cut] at first
  have mid := (callDebit checked).1
  have last := checked.later.charged
  simp [totalCosts,parentEvents,checked.early.count,checked.child.count,checked.later.count]
  omega

theorem combinedBound (checked : Checked d budget tr) :
    (parentEvents d.p tr).length + tr.middle.events.length + tr.last.halt.gas + 97 ≤ budget := by
  have before : tr.first.events.length + tr.first.last.gas ≤ budget := checked.early.bound
  rw [checked.cut] at before
  have child : tr.middle.events.length + tr.middle.halt.gas ≤ VMCalls.grant d.site + 1 :=
    checked.child.bound
  have spent : tr.middle.costs.sum + (usage tr.middle.halt).left = VMCalls.grant d.site :=
    checked.child.charged
  have used := (callDebit checked).1
  have minFee := (VMCalls.netCost (funded (prior checked) checked.route)).2.1
  have last := checked.later.bound
  have le : (usage tr.middle.halt).left ≤ tr.middle.halt.gas := by
    simp only [usage]
    split <;> omega
  simp only [parentEvents,List.length_append,List.length_cons]
  omega

theorem parentOrder (checked : Checked d budget tr) :
    (parentEvents d.p tr).Pairwise (fun e u => u.gas < e.gas) ∧
    ∀ e ∈ parentEvents d.p tr, Location d.p e ∧ e.gas ≤ budget := by
  have lower := (callDebit checked).2
  have bound := (prior checked).gasBound.1
  have below : ∀ e ∈ tr.last.events, e.gas < d.s.gas := by
    intro e h
    have seen := (checked.later.locations _ h).2
    omega
  rw [parentEvents,checked.cut]
  refine ⟨List.pairwise_append.mpr ⟨checked.early.decreasing,
    List.pairwise_cons.mpr ⟨below,checked.later.decreasing⟩,?_⟩,?_⟩
  · intro e early u rest
    have later := (checked.early.locations _ early).2.1
    rw [checked.cut] at later
    rcases List.mem_cons.mp rest with rfl|tail
    · exact later
    · exact Nat.lt_trans (below _ tail) later
  · intro e seen
    rcases List.mem_append.mp seen with early|rest
    · obtain ⟨safe,_,le⟩ := checked.early.locations _ early
      exact ⟨safe,le⟩
    rcases List.mem_cons.mp rest with rfl|tail
    · exact ⟨checked.site,bound⟩
    · exact ⟨(checked.later.locations _ tail).1,Nat.le_trans (Nat.le_of_lt (below _ tail)) bound⟩

theorem logCharges (checked : Checked d budget tr) :
    logGas (retained tr.last.halt) + VMCalls.net d.site ≤ (totalCosts d tr).sum := by
  have first : logGas tr.first.last.world.logs ≤ 0 + tr.first.costs.sum := checked.early.toll
  rw [checked.cut] at first
  have mid : logGas (after d tr.middle).logs ≤ logGas d.s.world.logs + tr.middle.costs.sum := by
    rw [after]
    split
    · exact checked.child.toll (by assumption)
    · exact Nat.le_add_right _ _
  simp only [retained]
  split
  · next success =>
      have last : logGas tr.last.halt.world.logs ≤
          logGas (after d tr.middle).logs + tr.last.costs.sum := checked.later.toll success
      simp [totalCosts]
      omega
  · simp [logGas,totalCosts]
    omega

theorem orderedLogs (checked : Checked d budget tr) :
    ∃ inner rest,
      tr.middle.halt.world.logs = tr.first.last.world.logs ++ inner ∧
      retained tr.last.halt = if tr.last.halt.why.success then
        tr.first.last.world.logs ++ (if tr.middle.halt.why.success then inner else []) ++ rest
      else [] := by
  obtain ⟨inner,middle⟩ := checked.child.preserved.logs
  obtain ⟨rest,later⟩ := checked.later.preserved.logs
  change tr.middle.halt.world.logs = d.s.world.logs ++ inner at middle
  change tr.last.halt.world.logs = (after d tr.middle).logs ++ rest at later
  rw [checked.cut]
  refine ⟨inner,rest,middle,?_⟩
  cases success : tr.middle.halt.why.success <;>
    simp [retained,later,after,success,middle,Request.marked,mark]

end Ghost.VMShared

#print axioms Ghost.VMShared.replayed
#print axioms Ghost.VMShared.outerBoundary
#print axioms Ghost.VMShared.replayUnique
#print axioms Ghost.VMShared.prior
#print axioms Ghost.VMShared.callDebit
#print axioms Ghost.VMShared.charge
#print axioms Ghost.VMShared.combinedBound
#print axioms Ghost.VMShared.parentOrder
#print axioms Ghost.VMShared.logCharges
#print axioms Ghost.VMShared.orderedLogs
