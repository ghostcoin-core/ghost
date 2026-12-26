import StatefulReadback

namespace Ghost.VMStateful

open Ghost.VMFlow

variable {d : Request} {tr : Run} {budget : Nat} {i : Nat} {e : Event}

theorem callerBoundary (checked : Checked d budget tr)
    (instr : VMStack.Boundary d.p.code 0 i)
    (seen : e ∈ parentEvents d.p tr) (later : i < e.pc) :
    VMStack.advance d.p.code i ≤ e.pc :=
  VMStack.separated instr ((parentOrder checked).2 e seen).1.boundary later

theorem childBoundary (checked : Checked d budget tr)
    (instr : VMStack.Boundary d.child.code 0 i)
    (seen : e ∈ tr.middle.events) (later : i < e.pc) :
    VMStack.advance d.child.code i ≤ e.pc :=
  VMStack.separated instr (checked.child.locations e seen).1.boundary later

theorem childFault (checked : Checked d budget tr) (bad : tr.middle.halt.why = .badJump) :
    (∃ e, tr.middle.events.getLast? = some e ∧ (e.opcode = 86 ∨ e.opcode = 87) ∧
      ¬destination d.child e.top) ∧
    (result tr.middle).credit = 0 ∧ after d tr.middle = d.marked ∧
    (resume d tr.middle).bytes = expanded d.s d.site ∧ (outcome d tr.middle).flag = 0 := by
  have failed : tr.middle.halt.why.success = false := by rw [bad]; rfl
  have fault : tr.middle.halt.why.exceptional := by rw [bad]; rfl
  have restored := (rollbackChild d tr failed).2.2
  refine ⟨checked.child.branch bad,?_,restored.1,(parentResult d tr.middle).2.2 fault,restored.2⟩
  rw [(childCredit _).1,usage,if_pos fault]

theorem parentFault (checked : Checked d budget tr) (bad : tr.last.halt.why = .badJump) :
    (∃ e, (parentEvents d.p tr).getLast? = some e ∧ (e.opcode = 86 ∨ e.opcode = 87) ∧
      ¬destination d.p e.top) ∧
    usage tr.last.halt = ⟨0,0⟩ ∧ logs d tr = [] ∧
    parentWorld d tr = (start d.p 0).world ∧ childWorld d tr = initialSlots d := by
  have failed : tr.last.halt.why.success = false := by rw [bad]; rfl
  obtain ⟨event,last,rejected⟩ := checked.later.branch bad
  have back := rollbackBoth d tr failed
  refine ⟨⟨event,?_,rejected⟩,by rw [usage,bad]; rfl,back.2.2.2.2.2,back.1,back.2.1⟩
  rw [parentEvents,List.getLast?_append]
  change (([VMFlow.event d.p tr.first.last] ++ tr.last.events).getLast?).or _ = _
  rw [List.getLast?_append,last]
  rfl

end Ghost.VMStateful

#print axioms Ghost.VMStateful.callerBoundary
#print axioms Ghost.VMStateful.childBoundary
#print axioms Ghost.VMStateful.childFault
#print axioms Ghost.VMStateful.parentFault
