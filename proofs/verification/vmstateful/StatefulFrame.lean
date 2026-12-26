import StatefulWalk

namespace Ghost.VMStateful

open Ghost.VMFlow
open Ghost.VMCalls (copyRun)
open Ghost.Rollback (Reference Account)

structure Played (p : Program) (a budget : Nat) (ro : Bool) (s : Machine) (f : Frame) : Prop where
  charged : f.costs.sum + (usage f.halt).left = s.gas
  count : f.costs.length = f.events.length
  bound : f.events.length + f.halt.gas ≤ s.gas + 1
  locations : ∀ e ∈ f.events, Location p e ∧ e.gas ≤ s.gas
  decreasing : f.events.Pairwise (fun e u => u.gas < e.gas)
  toll : f.halt.why.success → logGas f.halt.world.logs ≤ logGas s.world.logs + f.costs.sum
  known : Known budget f.halt
  preserved : Preserves s.world f.halt.world
  edits : owned a f.body
  mirror : ∀ {base : Account} {r : Reference}, Mirror p a base s.world (view r) →
    f.halt.why.success → Mirror p a base f.halt.world (view (copyRun r f.body))
  branch : f.halt.why = .badJump → ∃ e, f.events.getLast? = some e ∧
    (e.opcode = 86 ∨ e.opcode = 87) ∧ ¬destination p e.top
  protection : f.protection → ro ∧ f.halt.why = .invalid ∧ (usage f.halt).left = 0 ∧
    ∃ e, f.events.getLast? = some e ∧ writes.contains e.opcode

variable {p : Program} {a budget n : Nat} {ro : Bool} {s : Machine} {x : Part} {f : Frame}

theorem lastEvent (profile : Profile p) (past : Walked p a budget s x) :
    ∀ e ∈ x.events ++ [event p x.last], Location p e ∧ e.gas ≤ s.gas := by
  intro e atEnd
  rcases List.mem_append.mp atEnd with h|h
  · obtain ⟨safe,_,le⟩ := past.locations _ h
    exact ⟨safe,le⟩
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨location profile.width past.valid,Nat.le_of_add_left_le past.bound⟩

theorem lastDecreasing (past : Walked p a budget s x) :
    (x.events ++ [event p x.last]).Pairwise (fun e u => u.gas < e.gas) := by
  refine List.pairwise_append.mpr ⟨past.decreasing,by simp,?_⟩
  intro e first u last
  obtain rfl := List.mem_singleton.mp last
  exact (past.locations _ first).2.1

theorem blockedOwned (p : Program) (a : Nat) (s : Machine) : owned a (deniedWork p a s) := by
  simp only [deniedWork]
  split
  · exact storeScoped _ _ _ _ _ _ _ _
  · rfl

theorem finishFrame (profile : Profile p) (past : Walked p a budget s x)
    (last : finish p a ro x = some f) :
    Played p a budget ro s f ∧ f.events.length = x.events.length + 1 := by
  have bound := past.bound
  have charge := past.charged
  simp only [finish] at last
  split at last
  · contradiction
  split at last
  next h stop =>
    cases last
    have proper := stepExact profile.width profile.covered past.valid
    have fee := paidStep past.valid
    have kept := progress p x.last
    rw [stop] at proper fee kept
    obtain ⟨less,known,branch⟩ := proper
    refine ⟨⟨?_,?_,?_,lastEvent profile past,lastDecreasing past,?_,known,
      join past.preserved kept,?_,?_,?_,by intro h; contradiction⟩,
      by simp [done]⟩
    · cases exit : h.why.exceptional with
      | true => simpa [done,endCost,usage,exit] using charge
      | false =>
        have paid := fee exit
        simp [done,usage,endCost,exit]
        omega
    · simp [done,past.count]
    · simp only [done,List.length_append,List.length_singleton]
      omega
    · intro success
      change h.why.success at success
      have charged := logStep past.valid
      rw [stop] at charged
      have bill := charged success
      have paid := past.toll
      simp [done,endCost,Reason.exceptional,success]
      omega
    · simp only [done,owned,ownedStep,past.edits,Bool.and_self]
    · intro base r sync success
      have mirrored := mirrorStep (past.mirror sync) past.valid
      rw [stop] at mirrored
      exact mirrored success
    · intro bad
      exact ⟨_,by simp [done],faultEvent (branch bad)⟩
  next _ _ =>
    split at last
    · next denied =>
        cases last
        obtain ⟨readOnly,writer⟩ := Bool.and_eq_true_iff.mp denied
        refine ⟨⟨?_,?_,?_,lastEvent profile past,lastDecreasing past,
          (by intro h; contradiction),⟨by intro h; contradiction,by intro h; contradiction,by intro h; contradiction⟩,
          past.preserved,?_,by intro _ _ _ h; contradiction,by intro h; contradiction,?_⟩,by simp [protectedEnd]⟩
        · simpa [protectedEnd,usage,Reason.exceptional,Reason.success] using charge
        · simp [protectedEnd,past.count]
        · simp [protectedEnd]; omega
        · simp only [protectedEnd,owned,blockedOwned,past.edits,Bool.and_self]
        · exact fun _ => ⟨readOnly,rfl,rfl,event p x.last,by simp [protectedEnd],writer⟩
    · contradiction

theorem played (profile : Profile p) (ok : Valid p budget s) (run : play p a ro n s = some f) :
    Played p a budget ro s f ∧ f.events.length = n + 1 := by
  obtain ⟨x,before,last⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨past,count⟩ := walked profile ok before
  obtain ⟨result,size⟩ := finishFrame profile past last
  exact ⟨result,size.trans (congrArg Nat.succ count)⟩

end Ghost.VMStateful

#print axioms Ghost.VMStateful.lastEvent
#print axioms Ghost.VMStateful.lastDecreasing
#print axioms Ghost.VMStateful.blockedOwned
#print axioms Ghost.VMStateful.finishFrame
#print axioms Ghost.VMStateful.played
