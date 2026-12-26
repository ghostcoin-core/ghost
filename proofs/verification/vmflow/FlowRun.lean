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

-- A signal becomes visible at the chosen zero-based dispatch and remains
-- visible. The countdown uses no gas value or output from a recorded run.
def timedRun (p : Program) : Nat → Nat → Machine → Option Trace
  | 0,_,_ => none
  | fuel+1,index,s =>
    let current := {p with cancelAt := if index = 0 then some s.gas else none}
    match step current s with
    | .halt h => some ⟨[event p s],h⟩
    | .next t => (timedRun p fuel (index-1) t).map fun x => {x with events := event p s :: x.events}

-- Determine the cutoff from the uninterrupted prefix. The flag cannot
-- become visible if execution already ended before the selected event.
def cutoff (p : Program) : Nat → Machine → Option Nat
  | 0,s => some s.gas
  | index+1,s =>
    match step {p with cancelAt := none} s with
    | .halt _ => none
    | .next t => cutoff p index t

def scheduled (p : Program) (index : Nat) (s : Machine) := {p with cancelAt := cutoff p index s}

theorem noLaterJump (path : Executes p s tr) :
    tr.events.Pairwise (fun e _ => flagged p.cancelAt e.gas → ¬isJump e.opcode) := by
  induction path with
  | halt _ => simp
  | next move _ ih => exact List.pairwise_cons.mpr ⟨fun _ _ => noJumpAfter move,ih⟩

theorem Valid.sameCode {q : Program} (ok : Valid p budget s) (code : q.code = p.code) :
    Valid q budget s :=
  ⟨by rw [code]; exact ok.path,ok.aligned,ok.backing,ok.funded⟩

theorem cutoffBound (width : p.code.length+32 < 2^63) (profile : Covered p)
    (ok : Valid p budget s) {index m : Nat} (found : cutoff p index s = some m) :
    m ≤ s.gas ∧ (0 < index → m < s.gas) := by
  induction index generalizing s with
  | zero =>
    simp only [cutoff,Option.some.injEq] at found
    exact ⟨Nat.le_of_eq found.symm,by omega⟩
  | succ n ih =>
    simp only [cutoff] at found
    split at found
    · contradiction
    next t move =>
      have progress := stepExact (p := {p with cancelAt := none}) width profile (ok.sameCode rfl)
      rw [move] at progress
      have less := Nat.lt_of_le_of_lt (ih (progress.1.sameCode rfl) found).1 progress.2.1
      exact ⟨Nat.le_of_lt less,fun _ => less⟩

theorem activeSignal (width : p.code.length+32 < 2^63) (profile : Covered p)
    (ok : Valid p budget s) (fuel : Nat) {m : Nat} (active : s.gas ≤ m) :
    run {p with cancelAt := some m} fuel s = timedRun p fuel 0 s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    have same := sameFlag p s (a := some m) (b := some s.gas) (by simp [flagged,active])
    simp only [run,timedRun,↓reduceIte,Nat.zero_sub,← same]
    cases move : step {p with cancelAt := some m} s with
    | halt h => rfl
    | next t =>
      have progress := stepExact (p := {p with cancelAt := some m}) width profile (ok.sameCode rfl)
      rw [move] at progress
      have next := Nat.le_trans (Nat.le_of_lt progress.2.1) active
      simp only [ih (progress.1.sameCode rfl) next]
      rfl

theorem scheduledRun (width : p.code.length+32 < 2^63) (profile : Covered p)
    (ok : Valid p budget s) (fuel index : Nat) :
    run (scheduled p index s) fuel s = timedRun p fuel index s := by
  unfold scheduled
  induction index generalizing s fuel with
  | zero => exact activeSignal width profile ok fuel (Nat.le_refl _)
  | succ i ih =>
    cases fuel with
    | zero => rfl
    | succ n =>
      have same : step {p with cancelAt := cutoff p (i+1) s} s = step {p with cancelAt := none} s := by
        apply sameFlag
        cases found : cutoff p (i+1) s with
        | none => rfl
        | some m =>
          have less := (cutoffBound width profile ok found).2 (by omega)
          simp [flagged,Nat.not_le_of_gt less]
      simp only [run,timedRun,Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one,same]
      cases move : step {p with cancelAt := none} s with
      | halt h => rfl
      | next t =>
        have progress := stepExact (p := {p with cancelAt := none}) width profile (ok.sameCode rfl)
        rw [move] at progress
        simp only [cutoff,move,ih (progress.1.sameCode rfl) n]
        rfl

theorem timedTotal (width : p.code.length+32 < 2^63) (profile : supported p)
    (gas index : Nat) (small : gas < 2^63) :
    let q := scheduled p index (start p gas)
    ∃ tr, timedRun p (gas+1) index (start p gas) = some tr ∧
      run q (gas+1) (start q gas) = some tr ∧ Result q gas (start q gas) tr ∧
      tr.events.Pairwise (fun e _ => flagged q.cancelAt e.gas → ¬isJump e.opcode) := by
  let q := scheduled p index (start p gas)
  obtain ⟨tr,done,result⟩ := total (p := q) width profile gas small
  rw [← scheduledRun width ((supportExact p).mp profile) (beginFrame p gas small)]
  exact ⟨tr,done,done,result,noLaterJump (sound done).1⟩

def polling : Instruction → Bool
  | .plain action _ => action == .jump || action == .jumpi
  | _ => false

theorem pollBytes : (List.range 256).all (fun n =>
    polling (decode n) == decide (n = 86 ∨ n = 87)) := by decide +kernel

theorem nonPolling (p : Program) (s : Machine) (other : ¬isJump (opcode p s)) (a b : Option Nat) :
    step {p with cancelAt := a} s = step {p with cancelAt := b} s := by
  have no := List.all_eq_true.mp pollBytes _ (List.mem_range.mpr (index p s))
  unfold isJump at other
  simp only [beq_iff_eq,decide_eq_false other] at no
  have same : execute {p with cancelAt := a} s (decode (opcode p s)) =
      execute {p with cancelAt := b} s (decode (opcode p s)) := by
    cases kind : decode (opcode p s) with
    | plain op fee =>
      simp only [kind,polling] at no
      simp only [execute,ordinary,interrupted,no,Bool.and_false]
      rfl
    | _ => rfl
  simp only [step,← show opcode p s = VMStack.getOp p.code s.vm.pc from rfl,same]

-- The countdown does not need a gas or code bound. A visible signal
-- leaves a branch-free suffix unchanged, including its final effects.
theorem unchangedSuffix {k : Nat} (done : run {p with cancelAt := none} fuel s = some tr)
    (other : ∀ e ∈ tr.events.drop k, ¬isJump e.opcode) :
    timedRun p fuel k s = some tr := by
  induction fuel generalizing s tr k with
  | zero => contradiction
  | succ n ih =>
    have head : k = 0 → ¬isJump (opcode p s) := by
      intro active
      subst k
      apply other (event p s)
      simp only [List.drop_zero]
      cases (sound done).1 <;> exact List.mem_cons_self
    have agree : step {p with cancelAt := if k = 0 then some s.gas else none} s =
        step {p with cancelAt := none} s := by
      by_cases h : k = 0
      · exact nonPolling p s (head h) _ _
      · simp only [h,↓reduceIte]
    cases move : step {p with cancelAt := none} s with
    | halt h =>
      simp only [run,move,Option.some.injEq] at done
      simp only [timedRun,agree,move,← done]
      rfl
    | next t =>
      simp only [run,move] at done
      obtain ⟨tail,result,rfl⟩ := Option.map_eq_some_iff.mp done
      have rest : ∀ e ∈ tail.events.drop (k-1), ¬isJump e.opcode := by
        intro e member
        apply other
        cases k with
        | zero => exact List.mem_cons_of_mem _ member
        | succ i => simpa only [List.drop_succ_cons] using member
      simp only [timedRun,agree,move,ih result rest,Option.map_some]
      rfl

-- After the selected event becomes visible, only the final dispatch
-- can be a JUMP or JUMPI, even if the signal predated a failed gate.
theorem terminalBranch {k : Nat} (done : timedRun p fuel k s = some tr) :
    (tr.events.drop k).Pairwise (fun e _ => ¬isJump e.opcode) := by
  induction fuel generalizing s tr k with
  | zero => contradiction
  | succ n ih =>
    simp only [timedRun] at done
    split at done
    · simp only [Option.some.injEq] at done
      subst tr
      cases k <;> simp
    next t move =>
      obtain ⟨tail,result,rfl⟩ := Option.map_eq_some_iff.mp done
      cases k with
      | zero =>
        refine List.pairwise_cons.mpr ⟨fun _ _ => ?_,ih result⟩
        exact noJumpAfter (p := {p with cancelAt := some s.gas}) move (by simp [flagged])
      | succ i => exact ih (k := i) (tr := tail) result

def contactsOf : Step → List Contact
  | .next t => t.world.contacts
  | .halt h => h.world.contacts

theorem advancedContacts (p : Program) (s : Machine) (v : Nat) :
    contactsOf (advance p s v) = s.world.contacts := by
  unfold advance
  split <;> rfl

-- This observation log belongs to the tracer. It includes children
-- whose parent later rolled back its persistent effects.
theorem handlerContacts (p : Program) (s : Machine) (i : Instruction) :
    ∃ extra, contactsOf (execute p s i) = s.world.contacts ++ extra := by
  cases i with
  | stop | outside | invalid => exact ⟨[],by rw [List.append_nil]; rfl⟩
  | plain op cost =>
    refine ⟨[],?_⟩
    rw [List.append_nil]
    simp only [execute,ordinary]
    split
    · rfl
    split
    · rfl
    rw [advancedContacts]
    simp only [flatWorld]
    split <;> rfl
  | inspect q =>
    refine ⟨[],?_⟩
    rw [List.append_nil]
    simp only [execute,inspectAccount]
    split <;> first | rfl | rw [advancedContacts]; rfl
  | load =>
    refine ⟨[],?_⟩
    rw [List.append_nil]
    simp only [execute,loadSlot]
    split <;> first | rfl | rw [advancedContacts]; rfl
  | store =>
    refine ⟨[],?_⟩
    rw [List.append_nil]
    simp only [execute,storeSlot]
    split
    · rfl
    split
    · rfl
    split <;> first | rfl | rw [advancedContacts]; rfl
  | release =>
    refine ⟨[],?_⟩
    rw [List.append_nil]
    simp only [execute,releaseFunds]
    split
    · rfl
    split
    · rfl
    split <;> rfl
  | exponent =>
    refine ⟨[],?_⟩
    rw [List.append_nil]
    simp only [execute,exponentiate]
    split <;> first | rfl | rw [advancedContacts]
  | sized op =>
    refine ⟨[],?_⟩
    rw [List.append_nil]
    simp only [execute,memory]
    split
    · rfl
    · rfl
    split
    · rfl
    split
    · rfl
    rw [advancedContacts]
    rfl
  | invoke k =>
    simp only [execute,invoke]
    split
    · exact ⟨[],by rw [List.append_nil]; rfl⟩
    · exact ⟨[],by rw [List.append_nil]; rfl⟩
    rw [advancedContacts]
    simp only [resumedFrame,returnedWorld]
    split
    · exact ⟨_,rfl⟩
    · exact ⟨[],by rw [List.append_nil]⟩

theorem contactStep (p : Program) (s : Machine) :
    ∃ extra, contactsOf (step p s) = s.world.contacts ++ extra := by
  simp only [step]
  split
  · exact ⟨[],by rw [List.append_nil]; rfl⟩
  · exact ⟨[],by rw [List.append_nil]; rfl⟩
  · exact ⟨[],by rw [List.append_nil]; rfl⟩
  · exact handlerContacts _ _ _

theorem contactTrace (path : Executes p s tr) :
    ∃ extra, tr.halt.world.contacts = s.world.contacts ++ extra := by
  induction path with
  | @halt s h last =>
    have seen := contactStep p s
    rw [last] at seen
    exact seen
  | @next s t trace move tail ih =>
    obtain ⟨older,past⟩ := contactStep p s
    obtain ⟨newer,recent⟩ := ih
    rw [move,contactsOf] at past
    exact ⟨older ++ newer,by simp only [recent,past,List.append_assoc]⟩

def MatchesChildren (p : Program) (tr : Trace) :=
  p.children = tr.halt.world.contacts.map Contact.child ∧
  tr.halt.world.contacts.all Contact.allowed

-- A matched run uses the supplied endpoint and result at every entered
-- child. Neither the default observation nor clamping can change it.
theorem matchedContact {site : VMCalls.Site} {q : VMCalls.Parent} {next : VMStack.State}
    (entered : route p site = .entered q)
    (rest : Executes p {resumedFrame p s site with vm := next} tr)
    (matched : MatchesChildren p tr) :
    let x := contact p s site
    p.children[s.world.contacts.length]? = some x.child ∧
      x.allowed ∧ childAt p s site = x.child ∧
      (reply p s site).returnData = x.child.data ∧
      ((reply p s site).flag = 1 ↔ x.child.result = .success) := by
  obtain ⟨extra,endpoints⟩ := contactTrace rest
  simp only [resumedFrame,returnedWorld,entered,VMCalls.snapshots,↓reduceIte,
    List.append_assoc,List.singleton_append] at endpoints
  have input : p.children[s.world.contacts.length]? = some (contact p s site).child := by
    rw [matched.1,endpoints,List.getElem?_map,List.getElem?_append_right (Nat.le_refl _)]
    simp
  have allowed := List.all_eq_true.mp matched.2 (contact p s site) (by rw [endpoints]; simp)
  obtain ⟨bound,_,fault⟩ := of_decide_eq_true allowed
  obtain ⟨same,_,bytes,flag⟩ := childExact (s := s) entered input bound fault
  exact ⟨input,allowed,same,bytes,flag⟩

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
#print axioms Ghost.VMFlow.noLaterJump
#print axioms Ghost.VMFlow.Valid.sameCode
#print axioms Ghost.VMFlow.cutoffBound
#print axioms Ghost.VMFlow.activeSignal
#print axioms Ghost.VMFlow.scheduledRun
#print axioms Ghost.VMFlow.timedTotal
#print axioms Ghost.VMFlow.pollBytes
#print axioms Ghost.VMFlow.nonPolling
#print axioms Ghost.VMFlow.unchangedSuffix
#print axioms Ghost.VMFlow.terminalBranch
#print axioms Ghost.VMFlow.advancedContacts
#print axioms Ghost.VMFlow.handlerContacts
#print axioms Ghost.VMFlow.contactStep
#print axioms Ghost.VMFlow.contactTrace
#print axioms Ghost.VMFlow.matchedContact
