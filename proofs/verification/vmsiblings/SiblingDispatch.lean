import SiblingEvidence

namespace Ghost.VMSiblings

open Ghost.VMFlow
open Ghost.VMStateful (Profile exchange result outcome childCredit)
open Ghost.VMCalls (grant)
open Ghost.Rollback (Reference)
open Ghost.VMCalls (copyRun save)

-- Feed the whole ordered list of results to the original single-frame
-- interpreter. At each site the history cursor selects exactly one result.
def Turn.message (e : Env) (x : Turn) := exchange (x.site e) x.child

def Batch.messages (e : Env) (tr : Batch) := tr.turns.map (Turn.message e)

def source (e : Env) (all : List Contact) : Program :=
  {e.p with children := all.map Contact.child}

def cursor (s : Machine) (past : List Contact) : Machine :=
  {s with world := {s.world with contacts := past}}

-- The continuation outside the host ledger is the original CALL rule.
-- Child state changes, including its new slot warmth, take effect in the
-- separate Visit.advance theorem. In particular, the parent stack, PC,
-- debit, memory and response cannot be supplied as observations.
structure Instruction (e : Env) (all past : List Contact) (x : Turn) : Prop where
  exactChild : childAt (source e all) (cursor x.before.last past) (x.site e).site =
    childResult x.child.halt
  resumed : step (source e all) (cursor x.before.last past) = .next
    {x.current e with world := {(x.site e).marked with contacts := past ++ [x.message e]}}
  flag : (outcome (x.site e) x.child).flag = if x.child.halt.why.success then 1 else 0
  returned : (x.current e).response = if x.child.halt.why.exceptional then [] else x.child.halt.output
  failed : x.child.halt.why.exceptional → (x.current e).bytes = expanded x.before.last (x.site e).site

variable {e : Env} {budget : Nat} {s : Machine} {w : World} {x : Turn} {tr : Batch}

theorem Visit.instruction (v : Visit e budget s x) (profile : Profile e.p)
    (all past more : List Contact) (ordered : all = past ++ x.message e :: more) :
    Instruction e all past x := by
  let d := x.site e
  let p := source e all
  let atCall := cursor x.before.last past
  have width : atCall.vm.pc + 1 < 2^64 := by
    have small := profile.width
    have inside : atCall.vm.pc < e.p.code.length := v.run.inside
    omega
  have enough : (childResult x.child.halt).left ≤ grant d.site :=
    Nat.le_of_add_left_le (Nat.le_of_eq v.child.charged)
  have selected : p.children[atCall.world.contacts.length]? = some (childResult x.child.halt) := by
    change (all.map Contact.child)[past.length]? = _
    rw [ordered,List.map_append,List.getElem?_append_right (by simp)]
    simp only [List.length_map,Nat.sub_self,List.map_cons,List.getElem?_cons_zero]
    rfl
  have exactChild : childAt p atCall d.site = childResult x.child.halt := by
    simp only [childAt,selected,Option.getD_some,Nat.min_eq_left enough]
  have routed : route p d.site = .entered d.frame := v.run.entered
  have out : VMFlow.returned p atCall d.site = result x.child := by
    rw [VMFlow.returned,exactChild,routed]
    rfl
  have amount : (VMCalls.callee d.site.kind (caller p) (target p d.site) d.site.args).value =
      d.value := by
    change (VMCalls.callee d.k _ _ _).value = VMCalls.amount d.k _
    have kind : d.k = .call ∨ d.k = .static := v.run.kind
    rcases kind with h|h <;> rw [h] <;> rfl
  have msg : contact p atCall d.site = x.message e := by
    rw [contact,out,amount,(childCredit x.child).1]
    rfl
  have ret : reply p atCall (callSite p atCall d.k) = outcome d x.child := by
    change reply p atCall d.site = _
    rw [reply,out]
    rfl
  have post : returnedWorld p atCall (callSite p atCall d.k) =
      {d.marked with contacts := past ++ [x.message e]} := by
    change returnedWorld p atCall d.site = _
    rw [returnedWorld,routed,msg]
    rfl
  have dispatch := invokeDispatch (p := p) (s := atCall) d.k
    v.run.inside width v.run.found v.run.gate v.run.charged
  have rest := VMStateful.parentResult d x.child
  refine ⟨exactChild,?_,rest.1,rest.2.1,rest.2.2⟩
  simp only [resumedFrame,ret,post] at dispatch
  exact dispatch

-- The same result stream is used at every site. The cursor advances on
-- success, revert and exception, even if the parent's eventual exit fails.
def Stream (e : Env) (all : List Contact) : List Contact → Batch → Prop
  | past,.done .. => all = past
  | past,.more x rest =>
    Instruction e all past x ∧ Stream e all (past ++ [x.message e]) rest

theorem Verified.stream (ran : Verified e budget s w tr) (profile : Profile e.p)
    (past : List Contact) : Stream e (past ++ tr.messages e) past tr := by
  induction ran generalizing past with
  | done => simp [Stream,Batch.messages,Batch.turns]
  | @more _ x rest v _ ih =>
    refine ⟨v.instruction profile _ past (rest.messages e) rfl,?_⟩
    have later := ih (past ++ [x.message e])
    rw [List.append_assoc,List.singleton_append] at later
    exact later

theorem callOrder (e : Env) (tr : Batch) (r : Reference) :
    (tr.calls e r).map (fun c => c.interaction.call) = tr.messages e := by
  induction tr generalizing r with
  | done => rfl
  | more x rest ih =>
    rw [Batch.calls,List.map_cons,ih]
    rfl

theorem compiledStream {t : Trial} (present : t ∈ observed) (ok : Agrees t tr) :
    Stream t.input.env (t.observed.calls.map (fun c => c.interaction.call)) [] tr := by
  have accepted := List.all_eq_true.mp compiled _ present
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at accepted
  have profile : Profile t.input.env.p :=
    ⟨accepted.1.1.2,(supportExact _).mp accepted.1.1.1.2⟩
  rw [← ok.compared]
  change Stream _ ((tr.calls t.input.env (save t.input.r)).map _) _ _
  rw [callOrder]
  exact ok.checked.stream profile []

end Ghost.VMSiblings

#print axioms Ghost.VMSiblings.Visit.instruction
#print axioms Ghost.VMSiblings.Verified.stream
#print axioms Ghost.VMSiblings.callOrder
#print axioms Ghost.VMSiblings.compiledStream
