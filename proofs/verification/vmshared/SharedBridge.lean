import SharedReplay

namespace Ghost.VMShared

open Ghost.VMFlow
open Ghost.VMStateful (Profile Request Frame Run result outcome childCredit parentResult
  supplied callerTail tailRoom pushOne jumpIf jumpResult immediate pushed selectedEnd branchEnd
  parentEvents totalCosts)

variable {d : Request} {budget : Nat} {f : Frame} {tr : Run}

-- Replace the external result of the single-frame semantics by the
-- return computed by the child. Apart from ledger and trace columns,
-- the caller resumes at exactly the original handler's next state.
theorem callback (run : Entered d) (done : ChildDone d budget f) :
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
  have routed : route (supplied d f) d.site = .entered (frame d) := routed run
  have out : returned (supplied d f) d.s d.site = result f := by
    rw [returned,actual,routed]
    rfl
  refine ⟨actual,out,?_,by rw [reply,out]; rfl⟩
  have amount : (VMCalls.callee d.site.kind (caller (supplied d f))
      (target (supplied d f) d.site) d.site.args).value = (exchange d f).value := by
    change (VMCalls.callee d.k _ _ _).value = if inherited d.k then d.p.value else d.site.args 2
    rcases run.kind with h|h <;> rw [h] <;> rfl
  rw [contact,out,amount,(childCredit f).1]
  rfl

theorem parentStep (profile : Profile d.p) (run : Entered d) (done : ChildDone d budget f) :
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
  have routed : route (supplied d f) d.site = .entered (frame d) := routed run
  refine ⟨?_,?_⟩
  · simp only [resumedFrame,out] at dispatch
    exact dispatch
  · rw [returnedWorld,routed,calls.2.2.1]
    rfl

theorem flagBranch (profile : Profile d.p) (ok : Valid d.p budget d.s)
    (quiet : d.p.cancelAt = none) (found : opcode d.p (resume d f) = 96)
    (jump : opcode d.p (pushed d.p (resume d f)) = 87)
    (inside : (resume d f).vm.pc + 2 < d.p.code.length) (paid : 13 ≤ (resume d f).gas) :
    let s := resume d f
    let t := pushed d.p s
    step d.p s = .next t ∧ step d.p t = jumpResult d.p t (callerTail d)
      (if f.halt.why.success then 1 else 0) (immediate d.p s) := by
  let s := resume d f
  have stack : s.vm.stack = callerTail d ++ [if f.halt.why.success then 1 else 0] := by
    rw [← (parentResult d f).1]
    rfl
  have room := tailRoom profile ok
  have width := profile.width
  have entry : s.vm.pc + 2 < d.p.code.length := inside
  have enough : 13 ≤ s.gas := paid
  have limited : s.vm.stack.length < 1024 := by
    rw [stack,List.length_append,List.length_singleton]
    omega
  refine ⟨pushOne found (by omega) (by omega) limited (by omega),
    jumpIf jump inside width quiet ?_ room ?_⟩
  · exact congrArg (· ++ [immediate d.p s]) stack
  · change 10 ≤ s.gas - 3
    omega

theorem continuation {tr : Run} (profile : Profile d.p) (checked : Checked d budget tr)
    (quiet : d.p.cancelAt = none) (found : opcode d.p (resume d tr.middle) = 96)
    (jump : opcode d.p (pushed d.p (resume d tr.middle)) = 87) (paid : 13 ≤ (resume d tr.middle).gas) :
    let s := resume d tr.middle
    step d.p s = .next (pushed d.p s) ∧
    step d.p (pushed d.p s) = selectedEnd d.p s (callerTail d) tr.middle.halt.why.success := by
  have inside : (resume d tr.middle).vm.pc + 2 < d.p.code.length := by
    apply Nat.lt_of_not_ge
    intro outside
    have null := VMStack.outsideStop d.p.code _ outside
    change VMStack.getOp d.p.code ((resume d tr.middle).vm.pc + 2) = 87 at jump
    rw [null] at jump
    contradiction
  obtain ⟨first,second⟩ := flagBranch profile (prior checked) quiet found jump inside paid
  exact ⟨first,second.trans (branchEnd _ _ _ _)⟩

theorem childFault (checked : Checked d budget tr) (bad : tr.middle.halt.why = .badJump) :
    (∃ e, tr.middle.events.getLast? = some e ∧ (e.opcode = 86 ∨ e.opcode = 87) ∧
      ¬destination (child d) e.top) ∧
    (result tr.middle).credit = 0 ∧ (resume d tr.middle).world = d.marked ∧
    (resume d tr.middle).bytes = expanded d.s d.site ∧ (outcome d tr.middle).flag = 0 := by
  have fault : tr.middle.halt.why.exceptional := by rw [bad]; rfl
  refine ⟨checked.child.branch bad,?_,?_,(parentResult d tr.middle).2.2 fault,?_⟩
  · rw [(childCredit _).1,usage,if_pos fault]
  · rw [resume]; simp [after,bad,Reason.success]
  · rw [(parentResult d tr.middle).1,bad]; rfl

theorem callerBoundary (checked : Checked d budget tr) {i : Nat} {e : Event}
    (instr : VMStack.Boundary d.p.code 0 i) (seen : e ∈ parentEvents d.p tr) (later : i < e.pc) :
    VMStack.advance d.p.code i ≤ e.pc :=
  VMStack.separated instr ((parentOrder checked).2 e seen).1.boundary later

theorem childBoundary (checked : Checked d budget tr) {i : Nat} {e : Event}
    (instr : VMStack.Boundary d.peer.code 0 i) (seen : e ∈ tr.middle.events) (later : i < e.pc) :
    VMStack.advance d.peer.code i ≤ e.pc :=
  VMStack.separated instr (checked.child.locations e seen).1.boundary later

theorem childLogs (checked : Checked d budget tr)
    (outer : tr.last.halt.why.success) (inner : tr.middle.halt.why.success)
    {i : Nat} (inside : i < tr.middle.halt.world.logs.length) :
    (receiptLogs d.p tr.last.halt)[i]? = tr.middle.halt.world.logs[i]?.map
      (published (child d) (d.p.context.firstLog+i)) := by
  obtain ⟨rest,later⟩ := checked.later.preserved.logs
  change tr.last.halt.world.logs = (after d tr.middle).logs ++ rest at later
  rw [logIndex,retained,if_pos outer,later,after,if_pos inner,List.getElem?_append_left inside]
  rfl

theorem emitter (d : Request) (tr : Run) (l : Log) (seen : l ∈ receiptLogs d.p tr.last.halt) :
    l.address = d.a ∧ l.transaction = d.p.context.transaction ∧ l.txIndex = d.p.context.txIndex := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp seen
  exact ⟨rfl,rfl,rfl⟩

theorem logBound (checked : Checked d budget tr) (small : budget < 2^63)
    (earlier : d.p.context.firstLog < 2^63) :
    let ls := receiptLogs d.p tr.last.halt
    375 * ls.length ≤ logGas (ls.map Log.payload) ∧
    logGas (ls.map Log.payload) + 100 ≤ (totalCosts d tr).sum ∧
    d.p.context.firstLog + ls.length < 2^64 := by
  simp only [(publishedPayloads _ _).1,(publishedPayloads _ _).2]
  have minimum := logBase (retained tr.last.halt)
  have charges := logCharges checked
  have total := (charge checked).2
  have floor := (VMCalls.netCost (funded (prior checked) checked.route)).2.1
  exact ⟨minimum,by omega,by omega⟩

end Ghost.VMShared

#print axioms Ghost.VMShared.callback
#print axioms Ghost.VMShared.parentStep
#print axioms Ghost.VMShared.flagBranch
#print axioms Ghost.VMShared.continuation
#print axioms Ghost.VMShared.childFault
#print axioms Ghost.VMShared.callerBoundary
#print axioms Ghost.VMShared.childBoundary
#print axioms Ghost.VMShared.childLogs
#print axioms Ghost.VMShared.emitter
#print axioms Ghost.VMShared.logBound
