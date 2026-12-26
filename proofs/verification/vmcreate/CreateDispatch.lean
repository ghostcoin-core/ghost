import CreateCost

namespace Ghost.VMCreate

open Ghost.VMFlow

variable {p : Program} {c : Context} {s : Machine} {k : Method} {budget : Nat}
  {d : Dispatch} {r : Reply}

structure Sound (p : Program) (c : Context) (budget : Nat) (s : Machine) (d : Dispatch) : Prop where
  proper : Proper p budget s d.next
  paid : Debit s.gas d.cost d.next
  quiet : ∀ h, d.next = .halt h → d.attempt = none
  link : ∀ a, d.attempt = some a → host c a.input = some a.response ∧
    a.input = request a.input.kind s ∧ Ready a.input.kind s ∧
    opcode p s = a.input.kind.byte ∧ d.cost = fee a.input.kind s a.response

theorem ordinaryStep (width : p.code.length+32 < 2^63) (ok : Valid p budget s)
    (outside : method (opcode p s) = none) :
    Sound p c budget s ⟨step p s,price p s,none⟩ := by
  refine ⟨?_,paidStep ok,by simp,by simp⟩
  change Proper p budget s (step p s)
  by_cases inside : s.vm.pc < p.code.length
  · have allowed := ordinary (index p s) outside
    simp only [step]
    split
    · exact failed p budget s s.world (by simp)
    · exact failed p budget s s.world (by simp)
    next n forbidden =>
      simp only [VMStack.nodeGate,VMStack.blocked,Bool.false_and,Bool.false_eq_true,↓reduceIte] at forbidden
      split at forbidden <;> try contradiction
      split at forbidden <;> contradiction
    next selected => exact enter ok inside selected allowed
  · rw [implicitStop ok width (Nat.le_of_not_lt inside)]
    exact stop ok

theorem rejected {why : Reason}
    (fault : why = .overflow ∨ why = .underflow ∨ why = .noGas ∨ why = .gasOverflow) :
    Sound p c budget s (reject s why) := by
  refine ⟨failed p budget s s.world (by rcases fault with rfl|rfl|rfl|rfl <;> simp),?_,by simp [reject],by simp [reject]⟩
  rcases fault with rfl|rfl|rfl|rfl <;> exact fun h => by contradiction

theorem created (ok : Valid p budget s) (inside : s.vm.pc < p.code.length)
    (op : opcode p s = k.byte) (gate : admitted p s)
    (done : create p c k s = some d) :
    Sound p c budget s d := by
  simp only [create] at done
  split at done
  · cases done
    exact rejected (by simp)
  · cases done
    exact rejected (by simp)
  next paid =>
    obtain ⟨r,reply,rfl⟩ := Option.map_eq_some_iff.mp done
    have step := progress ok inside gate op paid reply
    refine ⟨step.1,step.2,?_,?_⟩
    · intro h
      have resumes := VMFlow.resumed inside gate (r.word c)
      rw [op] at resumes
      simp only [VMStack.nextPC,(rows k).2.2.2.2.2.1,Option.map_some] at resumes
      simp [resumeChild,advance,VMCreate.resumed,resumes]
    intro a seen
    cases seen
    exact ⟨reply,rfl,prepare ok paid,op,rfl⟩

theorem dispatchExact (width : p.code.length+32 < 2^63) (ok : Valid p budget s)
    (done : dispatch p c s = some d) :
    Sound p c budget s d := by
  unfold dispatch at done
  split at done
  next ordinary =>
    cases done
    exact ordinaryStep width ok ordinary
  next k found =>
    have inside : s.vm.pc < p.code.length := by
      apply Nat.lt_of_not_ge
      intro h
      rw [opcode,VMStack.outsideStop p.code s.vm.pc h] at found
      contradiction
    split at done
    · cases done
      exact rejected (by simp)
    · cases done
      exact rejected (by simp)
    · contradiction
    next gate => exact created ok inside (selection found) gate done

structure Record where
  halt : Halt
  events : List Event
  costs : List Nat
  attempts : List Attempt

def last (p : Program) (s : Machine) (d : Dispatch) (h : Halt) : Record :=
  ⟨h,[event p s],[if h.why.exceptional then s.gas else d.cost],d.attempt.toList⟩

def prepend (p : Program) (s : Machine) (d : Dispatch) (t : Record) : Record :=
  {t with
    events:=event p s :: t.events, costs:=d.cost :: t.costs,
    attempts:=d.attempt.toList ++ t.attempts}

def simulate (p : Program) (c : Context) : Nat → Machine → Option Record
  | 0,_ => none
  | fuel+1,s => (dispatch p c s).bind fun d =>
    match d.next with
    | .halt h => some (last p s d h)
    | .next t => (simulate p c fuel t).map (prepend p s d)

variable {fuel : Nat} {tr : Record}

structure Result (p : Program) (c : Context) (budget : Nat) (s : Machine) (tr : Record) : Prop where
  count : tr.costs.length = tr.events.length
  cost : tr.costs.sum + (usage tr.halt).left = s.gas
  size : tr.events.length + tr.halt.gas ≤ s.gas + 1
  exit : Known budget tr.halt
  safe : ∀ e ∈ tr.events, Location p e ∧ e.gas ≤ s.gas
  linked : ∀ x ∈ tr.attempts, host c x.input = some x.response ∧
    ∃ t, Valid p budget t ∧ Ready x.input.kind t ∧ x.input = request x.input.kind t ∧
      opcode p t = x.input.kind.byte ∧ fee x.input.kind t x.response ∈ tr.costs

end Ghost.VMCreate

#print axioms Ghost.VMCreate.ordinaryStep
#print axioms Ghost.VMCreate.rejected
#print axioms Ghost.VMCreate.created
#print axioms Ghost.VMCreate.dispatchExact
