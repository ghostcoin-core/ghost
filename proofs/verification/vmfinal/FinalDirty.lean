import FinalViews

namespace Ghost.VMFinal

open Ghost.VMCalls (copyRun save Work)
open Ghost.Rollback (Reference Edit applyEdit accountEdit change record dirtied put)
open Ghost.StateFinal (Backend Tx nodeFinish)
open Ghost.VMSiblings (Env Batch)

-- In this storage-only projection every change counted for a contract is
-- a surviving storageChange. Entries for other owners can be interleaved.
def Marks (a : Nat) (r : Reference) :=
  r.current.ledger.dirties a = ((logged a r).length : Int)

variable {a : Nat} {r : Reference} {x : Edit} {work : Work}

theorem markEdit (before : Marks a r) (ok : localOps (.edit x)) :
    Marks a (copyRun r (.edit x)) := by
  unfold Marks logged at *
  cases x with
  | storage b key v =>
    by_cases same : ((r.current.ledger.view.objects b).getD {}).storage key = v
    · simpa only [copyRun,applyEdit,change,if_pos same] using before
    · simp only [copyRun,applyEdit,change,if_neg same,accountEdit]
      cases find : r.current.ledger.view.objects b with
      | none => exact before
      | some old =>
        by_cases eq : a = b
        · subst b
          simp [record,dirtied,put,List.filterMap_append,capture,before]
        · simp [record,dirtied,put,List.filterMap_append,capture,eq,Ne.symm eq,before]
  | refund | log => simp [copyRun,applyEdit,change,record,dirtied,List.filterMap_append,capture,before]
  | address b =>
    by_cases hot : r.current.ledger.view.warm b <;>
      simp [copyRun,applyEdit,change,hot,record,dirtied,List.filterMap_append,capture,before]
  | slot b k =>
    by_cases hot : r.current.ledger.view.slots (b,k) <;>
      simp [copyRun,applyEdit,change,hot,record,dirtied,List.filterMap_append,capture,before]
  | transient b k v =>
    by_cases same : r.current.ledger.view.transient (b,k) = v <;>
      simp [copyRun,applyEdit,change,same,record,dirtied,List.filterMap_append,capture,before]
  | _ => contradiction

theorem marks (before : Marks a r) (ok : localOps work) : Marks a (copyRun r work) := by
  induction work generalizing r with
  | skip => exact before
  | edit _ => exact markEdit before ok
  | pair x y one two =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    exact two (one before left) right
  | scope failed child ih =>
    cases failed
    · exact ih (r := save r) before ok
    · exact before

variable {e : Env} {gas : Nat} {tr : Batch} {source : Backend} {db : Accounts}

theorem selected (ran : Ran e gas tr) {obj : Rollback.Account} {result : Run}
    (observed : Linked a obj (before e) (pending e tr) result) :
    (pending e tr).current.ledger.dirties a = (result.entries.length : Int) ∧
    decide (0 < (pending e tr).current.ledger.dirties a) = !result.entries.isEmpty := by
  have ok : localOps (tr.transaction e) := family ran
  have count : Marks a (pending e tr) := marks (r := before e) rfl ok
  unfold Marks at count
  rw [observed.history,show logged a (before e) = [] by rfl,List.nil_append] at count
  refine ⟨count,?_⟩
  rw [count]
  cases result.entries <;> simp

def finalize (source : Backend) (e : Env) (tr : Batch) (a : Nat) (obj : StateFinal.Account) :=
  let body := tr.transaction e
  let tx : Tx := {writes := writes a body,clearEmpty := true}
  let dirty := decide (0 < (pending e tr).current.ledger.dirties a)
  nodeFinish obj tx dirty (run source obj.cleared a obj.cells body).cells

theorem Execution.dirty (state : Execution source e gas tr db) (ran : Ran e gas tr)
    (atEnd : Boundary) :
    applyTx source e tr db atEnd =
      ⟨close (finalize source e tr e.p.context.address db.parent) atEnd,
        close (finalize source e tr e.b db.peer) atEnd⟩ := by
  simp only [applyTx,finalize,(selected ran state.parent).2,(selected ran state.peer).2,finishAccount]

end Ghost.VMFinal

#print axioms Ghost.VMFinal.markEdit
#print axioms Ghost.VMFinal.marks
#print axioms Ghost.VMFinal.selected
#print axioms Ghost.VMFinal.Execution.dirty
