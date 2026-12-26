import StatefulStatic

namespace Ghost.VMStateful

open Ghost.VMFlow

-- Relate the computed child to the original CALL-family handlers at the
-- interpreter boundary. No credit truncation is needed. The only extra
-- state in the continuation is the journal update proved separately.
def supplied (d : Request) (f : Frame) : Program :=
  {d.p with children := d.s.world.contacts.map Contact.child ++ [childResult f.halt]}

variable {d : Request} {budget : Nat} {f : Frame} {tr : Run}

theorem callback (run : d.Entered) (done : ChildDone d budget f) :
    childAt (supplied d f) d.s d.site = childResult f.halt ∧
    returned (supplied d f) d.s d.site = result f ∧
    contact (supplied d f) d.s d.site = exchange d f ∧
    reply (supplied d f) d.s d.site = outcome d f := by
  have enough : (childResult f.halt).left ≤ VMCalls.grant d.site :=
    Nat.le_of_add_left_le (Nat.le_of_eq done.charged)
  have actual : childAt (supplied d f) d.s d.site = childResult f.halt := by
    have correct : (supplied d f).children[d.s.world.contacts.length]? = some (childResult f.halt) := by
      simp only [supplied]
      rw [List.getElem?_append_right (by simp)]
      simp
    simp only [childAt,correct,Option.getD_some,Nat.min_eq_left enough]
  have routed : route (supplied d f) d.site = .entered d.frame := run.entered
  have out : returned (supplied d f) d.s d.site = result f := by
    rw [returned,actual,routed]
    rfl
  refine ⟨actual,out,?_,by rw [reply,out]; rfl⟩
  have amount : (VMCalls.callee d.site.kind (caller (supplied d f))
      (target (supplied d f) d.site) d.site.args).value = d.value := by
    change (VMCalls.callee d.k _ _ _).value = VMCalls.amount d.k _
    rcases run.kind with h|h <;> rw [h] <;> rfl
  rw [contact,out,amount,(childCredit f).1]
  rfl

theorem parentStep (profile : Profile d.p) (run : d.Entered) (done : ChildDone d budget f) :
    step (supplied d f) d.s = .next
      {resume d f with world := returnedWorld (supplied d f) d.s d.site} ∧
    (returnedWorld (supplied d f) d.s d.site).contacts =
      d.s.world.contacts ++ [exchange d f] := by
  have width : d.s.vm.pc + 1 < 2^64 := by
    have size := profile.width
    have inside := run.inside
    omega
  have dispatch := invokeDispatch (p := supplied d f) (s := d.s) d.k
    run.inside width run.found run.gate run.charged
  have calls := callback run done
  have out : reply (supplied d f) d.s (callSite (supplied d f) d.s d.k) = outcome d f :=
    calls.2.2.2
  have routed : route (supplied d f) d.site = .entered d.frame := run.entered
  refine ⟨?_,?_⟩
  · simp only [resumedFrame,out] at dispatch
    exact dispatch
  · rw [returnedWorld,routed,calls.2.2.1]
    rfl

theorem parentResult (d : Request) (f : Frame) :
    (outcome d f).flag = (if f.halt.why.success then 1 else 0) ∧
    (resume d f).response = (if f.halt.why.exceptional then [] else f.halt.output) ∧
    (f.halt.why.exceptional → (resume d f).bytes = expanded d.s d.site) := by
  have flag := (childCredit f).2
  simp only [resume,outcome,VMCalls.finish,result,VMCalls.childResult,Option.some.injEq,flag]
  refine ⟨trivial,rfl,?_⟩
  intro failed
  cases h : f.halt.why <;> simp [childResult,h,Reason.exceptional,Reason.success] at failed ⊢

theorem staticChild (checked : Checked d budget tr) (kind : d.k = .static) :
    keptValue d tr.middle = 0 ∧
    readSlot d.child (keptWorld d tr.middle).slots = readSlot d.child [] ∧
    (keptWorld d tr.middle).transient = [] ∧
    (after d tr.middle).counter = d.s.world.counter ∧
    (after d tr.middle).logs = d.s.world.logs := by
  obtain ⟨_,ran⟩ := checked.executed
  exact staticResult kind ran

end Ghost.VMStateful

#print axioms Ghost.VMStateful.callback
#print axioms Ghost.VMStateful.parentStep
#print axioms Ghost.VMStateful.parentResult
#print axioms Ghost.VMStateful.staticChild
