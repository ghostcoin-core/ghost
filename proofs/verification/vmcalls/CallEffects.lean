import CallJournal
import CallTrace

namespace Ghost.VMCalls

open Ghost.Rollback
open Ghost.VMMemory (Args)

-- Transfer/CreateAccount and the zero-value STATICCALL touch may each
-- generate several edits. The two executions in caller storage do neither.
def setup (k : Kind) (transfer touch : Work) : Work :=
  match k with
  | .call => transfer
  | .static => touch
  | .callCode | .delegate => .skip

def warm (r : Reference) (a : Args) : Reference :=
  { r with current := applyEdit r.current (.address (address a)) }

-- EIP-2929 warms the target during dynamic gas calculation. The callee
-- snapshots later, after any depth, policy and transfer checks pass.
def effects (a : Args) (path : Path) (x : Child) (prep code : Work) : Work :=
  let body := match path with
    | .entered _ => Work.pair prep code
    | .noCode => prep
    | _ => .skip
  .pair (.edit (.address (address a)))
    (if snapshots path then .scope (rollback x path) body else .skip)

theorem warmView (r : Reference) (a : Args) :
    let v := r.current.ledger.view
    (warm r a).current.ledger.view = { v with warm := put v.warm (address a) true } := by
  by_cases prev : r.current.ledger.view.warm (address a) = true
  · have same : put r.current.ledger.view.warm (address a) true = r.current.ledger.view.warm := by
      funext b
      by_cases isTarget : b = address a <;> simp [put,isTarget,prev]
    simp [warm,applyEdit,change,prev,same]
  · simp [warm,applyEdit,change,prev,record]

variable {a : Args} {path : Path} {x : Child} {q : Parent}
    {r : Reference} {prep code : Work}

theorem noSnapshot (r : Reference) (notStarted : snapshots path = false) :
    execute (project r) (effects a path x prep code) = some (project (warm r a)) := by
  simp only [effects,notStarted,Bool.false_eq_true,↓reduceIte]
  rfl

theorem skipCode (r : Reference) (a : Args) (x : Child) (prep code : Work) :
    execute (project r) (effects a .missing x prep code) = some (project (save (warm r a))) ∧
    execute (project r) (effects a .noCode x prep code) =
      execute (project (save (warm r a))) prep := by
  have snap := snapshotProject (warm r a)
  change execute (project (warm r a)) (.scope false .skip) = _ ∧
    execute (project (warm r a)) (.scope false prep) = _
  simp [execute,snap]

theorem failed (ok : Valid r) (err : x.result ≠ .success) (q : Parent) (a : Args) (prep code : Work) :
    ∃ after, execute (project r) (effects a (.entered q) x prep code) = some after ∧
      after.journal = (warm r a).current ∧ after.validRevisions = (project r).validRevisions ∧
      r.next < after.nextRevisionId := by
  have valid : Valid (warm r a) := validEdit _ ok _
  simp only [effects,snapshots,rollback,decide_eq_true err,↓reduceIte]
  exact restoreParent _ valid (.pair prep code)

theorem succeeded (ok : Valid r) (done : x.result = .success) (q : Parent) (a : Args) (prep code : Work) :
    execute (project r) (effects a (.entered q) x prep code) =
      execute (project (save (warm r a))) (.pair prep code) ∧
    ∃ added, (copyRun r (effects a (.entered q) x prep code)).live =
      r.live ++ ⟨r.next,(warm r a).current⟩ :: added := by
  have valid : Valid (warm r a) := validEdit _ ok _
  simp only [effects,snapshots,rollback,done,ne_eq,not_true_eq_false,decide_false,↓reduceIte]
  exact keepChild _ valid (.pair prep code)

-- Even successful writes and their warm targets disappear if an
-- enclosing frame subsequently fails. Earlier revisions stay live.
theorem parentFailed (ok : Valid r) (before after : Work) (a : Args) (path : Path)
    (x : Child) (prep code : Work) :
    ∃ last, execute (project r)
      (.scope true (.pair before (.pair (effects a path x prep code) after))) = some last ∧
      last.journal = r.current ∧ last.validRevisions = (project r).validRevisions ∧
      r.next < last.nextRevisionId :=
  restoreParent r ok _

-- A failed subcall can return spendable gas without retaining any
-- child's refund counter edits or writes, even across nested calls.
theorem failedSettlement {s : Site} {p : Parent} {t : Target} (ok : Valid r)
    (paid : Funded s) (route : dispatch s.kind p t s.args = .entered q)
    (trace : FrameGas q.depth (grant s) x.left) (err : x.result ≠ .success)
    (mem : List UInt8) (transfer touch code : Work) :
    ∃ after out,
      execute (project r) (effects s.args (dispatch s.kind p t s.args) x
        (setup s.kind transfer touch) code) = some after ∧
      parentResult s mem (dispatch s.kind p t s.args) x = some out ∧
      out.flag = 0 ∧ out.returnData = x.data ∧
      out.gas + (if x.result = .revert then grant s - x.left else grant s) + net s = s.gas ∧
      after.journal.ledger.view.refund = r.current.ledger.view.refund ∧
      after.journal.ledger.view = { r.current.ledger.view with
        warm := put r.current.ledger.view.warm (address s.args) true } := by
  rw [route]
  obtain ⟨after,ran,recovered,_,_⟩ := failed ok err q s.args (setup s.kind transfer touch) code
  have state := congrArg (fun j : Journal => j.ledger.view) recovered
  have same := state.trans (warmView r s.args)
  have refund := congrArg View.refund same
  refine ⟨after,finish s.kind s.args (debit s) mem (childResult x),
    ran,rfl,?_,rfl,?_,refund,same⟩
  · simp [finish,childResult,err]
  · have gas := (nestedGas paid trace mem).1
    cases e : x.result with
    | success => contradiction
    | revert => simpa only [reverted x e,↓reduceIte] using gas
    | exception => simpa [exceptional x e] using gas

end Ghost.VMCalls

#print axioms Ghost.VMCalls.warmView
#print axioms Ghost.VMCalls.noSnapshot
#print axioms Ghost.VMCalls.skipCode
#print axioms Ghost.VMCalls.failed
#print axioms Ghost.VMCalls.succeeded
#print axioms Ghost.VMCalls.parentFailed
#print axioms Ghost.VMCalls.failedSettlement
