import SiblingGas

namespace Ghost.VMSiblings

open Ghost.VMFlow

def Batch.turns : Batch → List Turn
  | .done .. => []
  | .more x rest => x :: rest.turns

def Turn.emits (x : Turn) (i : Nat) :=
  x.child.halt.why.success ∧ x.before.last.world.logs.length ≤ i ∧ i < x.child.halt.world.logs.length

instance (x : Turn) (i : Nat) : Decidable (x.emits i) := by unfold Turn.emits; infer_instance

-- Successful children occupy separate intervals of the payload list.
-- A failed child cannot claim its discarded ordinals, even when a
-- later sibling reuses them in the same transaction.
def Batch.source (e : Env) (i : Nat) : Batch → Program
  | .done .. => e.p
  | .more x rest => if x.emits i then (x.site e).child else source e i rest

def Batch.logs (e : Env) (tr : Batch) : List Log :=
  ((VMFlow.retained tr.tail.halt).zipIdx).map fun r =>
    published (tr.source e r.2) (e.p.context.firstLog+r.2) r.1

def Batch.resolve (e : Env) (tr : Batch) (ref : Nat × Nat) : Option Log :=
  tr.tail.halt.world.logs[ref.2]?.map (published (tr.source e ref.2) ref.1)

variable {e : Env} {budget i : Nat} {s : Machine} {w : World} {x : Turn} {tr : Batch}

theorem logIndex (e : Env) (tr : Batch) (i : Nat) :
    (tr.logs e)[i]? = (retained tr.tail.halt)[i]?.map
      (published (tr.source e i) (e.p.context.firstLog+i)) := by
  simp [Batch.logs,List.getElem?_zipIdx,Function.comp_def]

theorem logReferences (e : Env) (tr : Batch) :
    (logRefs e.p (retained tr.tail.halt).length).map (tr.resolve e) = (tr.logs e).map some := by
  cases success : tr.tail.halt.why.success with
  | false => simp [logRefs,retained,success,Batch.logs]
  | true =>
    apply List.ext_getElem (by simp [logRefs,Batch.logs])
    intro i hi hj
    have inside : i < tr.tail.halt.world.logs.length := by simpa [logRefs,retained,success] using hi
    simp [logRefs,Batch.resolve,retained,Batch.logs,success,inside,List.getElem_zipIdx]

theorem Turn.resumed (x : Turn) (e : Env) :
    (x.current e).world.logs =
      if x.child.halt.why.success then x.child.halt.world.logs else x.before.last.world.logs := by
  cases success : x.child.halt.why.success <;> simp only [Turn.current,again,nextParent,success] <;> rfl

theorem Visit.grows (v : Visit e budget s x) :
    s.world.logs.length ≤ x.before.last.world.logs.length ∧
    ∃ more, (x.current e).world.logs = s.world.logs ++ more := by
  obtain ⟨early,past⟩ := v.prefixRun.preserved.logs
  obtain ⟨late,done⟩ := v.child.preserved.logs
  change x.child.halt.world.logs = x.before.last.world.logs ++ late at done
  rw [Turn.resumed,done,past]
  exact ⟨by simp,early ++ (if x.child.halt.why.success then late else []),by split <;> simp_all⟩

theorem Verified.logsGrow (ran : Verified e budget s w tr) :
    ∃ more, tr.tail.halt.world.logs = s.world.logs ++ more := by
  induction ran with
  | done f _ => exact f.preserved.logs
  | more v _ ih =>
    obtain ⟨early,past⟩ := v.grows.2
    obtain ⟨late,done⟩ := ih
    exact ⟨early ++ late,by rw [Batch.tail,done,past,List.append_assoc]⟩

theorem Verified.lower (ran : Verified e budget s w tr) (present : x ∈ tr.turns) :
    s.world.logs.length ≤ x.before.last.world.logs.length := by
  induction ran with
  | done => contradiction
  | @more s y rest v _ ih =>
    rcases List.mem_cons.mp present with rfl | member
    · exact v.grows.1
    · obtain ⟨added,past⟩ := v.grows.2
      have step := ih member
      rw [past,List.length_append] at step
      omega

theorem Verified.emitter (ran : Verified e budget s w tr) (present : x ∈ tr.turns)
    (inside : x.emits i) :
    tr.source e i = (x.site e).child ∧ tr.tail.halt.world.logs[i]? = x.child.halt.world.logs[i]? := by
  induction ran with
  | done => contradiction
  | @more s y rest v tail ih =>
    rcases List.mem_cons.mp present with rfl | member
    · obtain ⟨added,stored⟩ := tail.logsGrow
      rw [Batch.source,if_pos inside,Batch.tail,stored,Turn.resumed,if_pos inside.1,
        List.getElem?_append_left inside.2.2]
      exact ⟨rfl,rfl⟩
    · have lower := tail.lower member
      have previous : ¬ y.emits i := by
        intro claimed
        rw [Turn.resumed,if_pos claimed.1] at lower
        exact Nat.not_lt.mpr (Nat.le_trans lower inside.2.1) claimed.2.2
      rw [Batch.source,if_neg previous]
      exact ih member

theorem Verified.childLog (ran : Verified e budget s w tr) (success : tr.tail.halt.why.success)
    (present : x ∈ tr.turns) (inside : x.emits i) :
    (tr.logs e)[i]? = x.child.halt.world.logs[i]?.map
      (published (x.site e).child (e.p.context.firstLog+i)) := by
  obtain ⟨source,bytes⟩ := ran.emitter present inside
  rw [logIndex,retained,if_pos success,source,bytes]

theorem parentLog (tr : Batch) (e : Env) (outside : ∀ x ∈ tr.turns, ¬ x.emits i) :
    (tr.logs e)[i]? = (receiptLogs e.p tr.tail.halt)[i]? := by
  have owner : tr.source e i = e.p := by
    induction tr with
    | done => rfl
    | more y later ih =>
      rw [Batch.source,if_neg (outside y (by simp [Batch.turns]))]
      exact ih (fun z h => outside z (List.mem_cons_of_mem _ h))
  rw [logIndex,VMFlow.logIndex,owner]

end Ghost.VMSiblings

#print axioms Ghost.VMSiblings.logIndex
#print axioms Ghost.VMSiblings.logReferences
#print axioms Ghost.VMSiblings.Turn.resumed
#print axioms Ghost.VMSiblings.Visit.grows
#print axioms Ghost.VMSiblings.Verified.logsGrow
#print axioms Ghost.VMSiblings.Verified.lower
#print axioms Ghost.VMSiblings.Verified.emitter
#print axioms Ghost.VMSiblings.Verified.childLog
#print axioms Ghost.VMSiblings.parentLog
