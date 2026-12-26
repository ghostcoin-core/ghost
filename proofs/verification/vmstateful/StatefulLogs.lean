import StatefulBudget

namespace Ghost.VMStateful

open Ghost.VMFlow

-- Both contracts use a single transaction-wide ordinal. The nested
-- interval can contribute entries only if both calls succeeded.
def source (d : Request) (tr : Run) (i : Nat) : Program :=
  if tr.middle.halt.why.success ∧ d.s.world.logs.length ≤ i ∧ i < tr.middle.halt.world.logs.length
    then d.child else d.p

def logs (d : Request) (tr : Run) : List Log :=
  ((retained tr.last.halt).zipIdx).map fun r =>
    published (source d tr r.2) (d.p.context.firstLog+r.2) r.1

def resolve (d : Request) (tr : Run) (ref : Nat × Nat) : Option Log :=
  tr.last.halt.world.logs[ref.2]?.map (published (source d tr ref.2) ref.1)

theorem logIndex (d : Request) (tr : Run) (i : Nat) :
    (logs d tr)[i]? = (retained tr.last.halt)[i]?.map
      (published (source d tr i) (d.p.context.firstLog+i)) := by
  simp [logs,List.getElem?_zipIdx,Function.comp_def]

theorem logPayloads (d : Request) (tr : Run) :
    (logs d tr).map Log.payload = retained tr.last.halt ∧
    (logs d tr).length = (retained tr.last.halt).length := by
  refine ⟨?_,by simp [logs]⟩
  rw [logs,List.map_map]
  exact List.zipIdx_map_fst _ _

theorem logReferences (d : Request) (tr : Run) :
    (logRefs d.p (retained tr.last.halt).length).map (resolve d tr) = (logs d tr).map some := by
  cases success : tr.last.halt.why.success with
  | false => simp [logRefs,retained,success,logs]
  | true =>
    apply List.ext_getElem (by simp [logRefs,logs])
    intro i hi hj
    have inside : i < tr.last.halt.world.logs.length := by simpa [logRefs,retained,success] using hi
    simp [logRefs,resolve,retained,logs,success,inside,List.getElem_zipIdx]

variable {d : Request} {budget : Nat} {tr : Run}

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
    simp [retained,later,after,success,shared,middle,Request.marked,mark]

theorem emittedByChild (checked : Checked d budget tr)
    (outer : tr.last.halt.why.success) (inner : tr.middle.halt.why.success)
    {i : Nat} (beginAt : d.s.world.logs.length ≤ i) (endAt : i < tr.middle.halt.world.logs.length) :
    (logs d tr)[i]? = tr.middle.halt.world.logs[i]?.map
      (published d.child (d.p.context.firstLog+i)) := by
  obtain ⟨rest,later⟩ := checked.later.preserved.logs
  change tr.last.halt.world.logs = (after d tr.middle).logs ++ rest at later
  rw [logIndex,retained,if_pos outer,later,after,if_pos inner]
  simp only [shared,List.getElem?_append_left endAt,source,if_pos (And.intro inner (And.intro beginAt endAt))]

theorem parentOnly (d : Request) (tr : Run) (failed : tr.middle.halt.why.success = false) (i : Nat) :
    (logs d tr)[i]? = (receiptLogs d.p tr.last.halt)[i]? := by
  rw [logIndex,VMFlow.logIndex]
  simp [source,failed]

theorem logBound (checked : Checked d budget tr) (small : budget < 2^63)
    (earlier : d.p.context.firstLog < 2^63) :
    375 * (logs d tr).length ≤ logGas ((logs d tr).map Log.payload) ∧
    logGas ((logs d tr).map Log.payload) + 100 ≤ (totalCosts d tr).sum ∧
    d.p.context.firstLog + (logs d tr).length < 2^64 := by
  rw [(logPayloads _ _).1,(logPayloads _ _).2]
  have minimum := logBase (retained tr.last.halt)
  have charges := logCharges checked
  have total := (charge checked).2
  have floor := (VMCalls.netCost (paidCall (prior checked) checked.route)).2.1
  exact ⟨minimum,by omega,by omega⟩

end Ghost.VMStateful

#print axioms Ghost.VMStateful.logIndex
#print axioms Ghost.VMStateful.logPayloads
#print axioms Ghost.VMStateful.logReferences
#print axioms Ghost.VMStateful.orderedLogs
#print axioms Ghost.VMStateful.emittedByChild
#print axioms Ghost.VMStateful.parentOnly
#print axioms Ghost.VMStateful.logBound
