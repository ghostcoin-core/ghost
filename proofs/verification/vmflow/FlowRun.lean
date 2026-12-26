import FlowStep

namespace Ghost.VMFlow

-- Executions are finite closures of the executable step. No step limit
-- or termination assumption is part of this relation.
inductive Executes (p : Program) : Machine → Trace → Prop
  | halt {s : Machine} {h : Halt} (endStep : step p s = .halt h) :
      Executes p s ⟨[event p s],h⟩
  | next {s t : Machine} {tr : Trace} (move : step p s = .next t) (tail : Executes p t tr) :
      Executes p s {tr with events := event p s :: tr.events}

variable {p : Program} {s : Machine} {tr : Trace} {budget fuel : Nat}

theorem sound (done : run p fuel s = some tr) : Executes p s tr ∧ tr.events.length ≤ fuel := by
  induction fuel generalizing s tr with
  | zero => contradiction
  | succ n ih =>
    cases status : step p s with
    | halt h =>
      simp only [run,status,Option.some.injEq] at done
      subst tr
      exact ⟨.halt status,by simp⟩
    | next t =>
      simp only [run,status] at done
      obtain ⟨tail,result,rfl⟩ := Option.map_eq_some_iff.mp done
      obtain ⟨path,short⟩ := ih result
      exact ⟨.next status path,Nat.succ_le_succ short⟩

theorem complete (path : Executes p s tr) (enough : tr.events.length ≤ fuel) :
    run p fuel s = some tr := by
  induction path generalizing fuel with
  | halt exit =>
    cases fuel with
    | zero => simp at enough
    | succ n => simp [run,exit]
  | next move tail ih =>
    cases fuel with
    | zero => simp at enough
    | succ n =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at enough
      simp [run,move,ih enough]

theorem unique {other : Trace} (left : Executes p s tr) (right : Executes p s other) : tr = other := by
  have a := complete left (Nat.le_max_left tr.events.length other.events.length)
  have b := complete right (Nat.le_max_right tr.events.length other.events.length)
  exact Option.some.inj (a.symm.trans b)

theorem terminates (width : p.code.length+32 < 2^63) (profile : Covered p)
    (ok : Valid p budget s) (enough : s.gas < fuel) :
    ∃ result, run p fuel s = some result := by
  induction fuel generalizing s with
  | zero => omega
  | succ n ih =>
    have proper := stepExact width profile ok
    cases status : step p s with
    | halt h => exact ⟨⟨[event p s],h⟩,by simp [run,status]⟩
    | next t =>
      rw [status] at proper
      obtain ⟨ready,less,_⟩ := proper
      obtain ⟨tail,rest⟩ := ih ready (by omega)
      exact ⟨{tail with events := event p s :: tail.events},by simp [run,status,rest]⟩

structure Location (p : Program) (e : Event) : Prop where
  boundary : VMStack.Boundary p.code 0 e.pc
  pc : e.pc ≤ p.code.length+32
  stack : e.depth ≤ 1024
  byte : e.opcode = VMStack.getOp p.code e.pc

structure Result (p : Program) (budget : Nat) (s : Machine) (tr : Trace) : Prop where
  known : Known budget tr.halt
  nonempty : 0 < tr.events.length
  exactBound : tr.events.length + tr.halt.gas ≤ s.gas + 1
  decreasing : tr.events.Pairwise (fun a b => b.gas < a.gas)
  safe : ∀ e ∈ tr.events, Location p e ∧ e.gas ≤ s.gas
  bad : tr.halt.why = .badJump → ∃ e ∈ tr.events, (e.opcode = 86 ∨ e.opcode = 87) ∧ ¬destination p e.top

theorem location (width : p.code.length+32 < 2^63) (ok : Valid p budget s) :
    Location p (event p s) := by
  obtain ⟨path,pc,stack⟩ := VMStack.reachable width ok.path
  exact ⟨path,pc,stack,rfl⟩

theorem branchTags : (List.range 256).all (fun op => decide
    (((row op).handler = .jump → op = 86) ∧ ((row op).handler = .jumpi → op = 87))) = true := by decide +kernel

theorem faultEvent (bad : badTarget p s) :
    ((event p s).opcode = 86 ∨ (event p s).opcode = 87) ∧ ¬destination p (event p s).top := by
  have tags := of_decide_eq_true (List.all_eq_true.mp branchTags _ (List.mem_range.mpr (index p s)))
  obtain ⟨branch,invalid⟩ := bad
  refine ⟨?_,invalid⟩
  rcases branch with jump | ⟨jump,_⟩
  · exact .inl (tags.1 jump)
  · exact .inr (tags.2 jump)

theorem executed (width : p.code.length+32 < 2^63) (profile : Covered p)
    (ok : Valid p budget s) (path : Executes p s tr) : Result p budget s tr := by
  induction path with
  | @halt s h last =>
    have proper := stepExact width profile ok
    rw [last] at proper
    obtain ⟨less,known,invalid⟩ := proper
    refine ⟨known,by simp,?_,by simp,?_,?_⟩
    · simp only [List.length_cons,List.length_nil]
      omega
    · intro e member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨location width ok,Nat.le_refl _⟩
    · intro failed
      exact ⟨_,List.mem_singleton_self _,faultEvent (invalid failed)⟩
  | @next s t rest move tail ih =>
    have proper := stepExact width profile ok
    rw [move] at proper
    obtain ⟨ready,less,_⟩ := proper
    have sub := ih ready
    refine ⟨sub.known,by simp,?_,?_,?_,?_⟩
    · have cost := sub.exactBound
      simp only [List.length_cons]
      omega
    · exact List.pairwise_cons.mpr ⟨fun e mem => Nat.lt_of_le_of_lt (sub.safe e mem).2 less,sub.decreasing⟩
    · intro e member
      rcases List.mem_cons.mp member with rfl|later
      · exact ⟨location width ok,Nat.le_refl _⟩
      · exact ⟨(sub.safe e later).1,Nat.le_trans (sub.safe e later).2 (Nat.le_of_lt less)⟩
    · intro failed
      obtain ⟨e,member,fault⟩ := sub.bad failed
      exact ⟨e,.tail _ member,fault⟩

theorem noData (result : Result p budget s tr) {i : Nat} (instr : VMStack.Boundary p.code 0 i)
    {e : Event} (seen : e ∈ tr.events) (later : i < e.pc) : VMStack.advance p.code i ≤ e.pc :=
  VMStack.separated instr (result.safe e seen).1.boundary later

theorem total (width : p.code.length+32 < 2^63) (profile : supported p) (gas : Nat)
    (small : gas < 2^63) :
    ∃ result, run p (gas+1) (start p gas) = some result ∧ Result p gas (start p gas) result := by
  have admittedCode := (supportExact p).mp profile
  have ok := beginFrame p gas small
  obtain ⟨tr,done⟩ := terminates width admittedCode ok (Nat.lt_succ_self gas)
  exact ⟨tr,done,executed width admittedCode ok (sound done).1⟩

end Ghost.VMFlow

#print axioms Ghost.VMFlow.sound
#print axioms Ghost.VMFlow.complete
#print axioms Ghost.VMFlow.unique
#print axioms Ghost.VMFlow.terminates
#print axioms Ghost.VMFlow.location
#print axioms Ghost.VMFlow.branchTags
#print axioms Ghost.VMFlow.faultEvent
#print axioms Ghost.VMFlow.executed
#print axioms Ghost.VMFlow.noData
#print axioms Ghost.VMFlow.total
