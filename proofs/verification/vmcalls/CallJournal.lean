import RollbackTrace
import CallRules

namespace Ghost.VMCalls

open Ghost.Rollback

-- Within a transaction a call may itself contain arbitrarily many
-- nested journal scopes, including earlier successful child snapshots.
inductive Work where
  | skip
  | edit (change : Edit)
  | pair (first second : Work)
  | scope (failed : Bool) (child : Work)

def execute (s : Database) : Work → Option Database
  | .skip => some s
  | .edit x => some {s with journal := applyEdit s.journal x}
  | .pair x y => (execute s x).bind fun t => execute t y
  | .scope failed child =>
    let (id,saved) := snapshot s
    (execute saved child).bind fun t => if failed then revert t id else some t

def save (r : Reference) : Reference := ⟨r.current,r.live ++ [⟨r.next,r.current⟩],r.next+1⟩

-- Independent specification with a full copy of the old journal.
def copyRun (r : Reference) : Work → Reference
  | .skip => r
  | .edit x => {r with current := applyEdit r.current x}
  | .pair x y => copyRun (copyRun r x) y
  | .scope failed child =>
    let after := copyRun (save r) child
    if failed then ⟨r.current,r.live,after.next⟩ else after

theorem snapshotProject (r : Reference) :
    snapshot (project r) = (r.next,project (save r)) := by
  simp [snapshot,project,save,Copy.pos]

structure Corresponds (r : Reference) (body : Work) : Prop where
  run : execute (project r) body = some (project (copyRun r body))
  valid : Valid (copyRun r body)
  suffix : ∃ added, (copyRun r body).live = r.live ++ added
  next : r.next ≤ (copyRun r body).next

theorem nestedScopes (r : Reference) (ok : Valid r) (body : Work) : Corresponds r body := by
  induction body generalizing r with
  | skip => exact ⟨rfl,ok,⟨[],by simp [copyRun]⟩,Nat.le_refl _⟩
  | edit x => exact ⟨rfl,validEdit _ ok _,⟨[],by simp [copyRun]⟩,Nat.le_refl _⟩
  | pair x y left right =>
    have one := left r ok
    have two := right (copyRun r x) one.valid
    obtain ⟨as,first⟩ := one.suffix
    obtain ⟨bs,second⟩ := two.suffix
    refine ⟨?_,two.valid,⟨as++bs,?_⟩,Nat.le_trans one.next two.next⟩
    · simp only [execute,one.run,Option.bind_some,two.run,copyRun]
    · simp only [copyRun,second,first,List.append_assoc]
  | scope failed child ih =>
    have sub := ih (save r) (validSave r ok)
    obtain ⟨added,extra⟩ := sub.suffix
    have layout : (copyRun (save r) child).live = r.live ++ (⟨r.next,r.current⟩ : Copy) :: added := by
      rw [extra]
      simp [save]
    have future : r.next < (copyRun (save r) child).next := sub.next
    cases failed with
    | false =>
      refine ⟨?_,sub.valid,⟨⟨r.next,r.current⟩::added,layout⟩,Nat.le_of_lt future⟩
      simp only [execute,snapshotProject,sub.run,Option.bind_some,Bool.false_eq_true,↓reduceIte,copyRun]
    | true =>
      obtain ⟨undo,valid⟩ := restoreCopy _ sub.valid _ _ _ layout
      refine ⟨?_,valid,⟨[],by simp [copyRun]⟩,Nat.le_of_lt future⟩
      simp only [execute,snapshotProject,sub.run,Option.bind_some,↓reduceIte,copyRun]
      exact undo

theorem restoreParent (r : Reference) (ok : Valid r) (body : Work) :
    ∃ after, execute (project r) (.scope true body) = some after ∧
      after.journal = r.current ∧ after.validRevisions = (project r).validRevisions ∧
      r.next < after.nextRevisionId := by
  have result := nestedScopes r ok (.scope true body)
  have later := (nestedScopes (save r) (validSave _ ok) body).next
  exact ⟨_,result.run,rfl,rfl,later⟩

theorem keepChild (r : Reference) (ok : Valid r) (body : Work) :
    execute (project r) (.scope false body) = execute (project (save r)) body ∧
    ∃ added, (copyRun r (.scope false body)).live = r.live ++ ⟨r.next,r.current⟩ :: added := by
  have before := nestedScopes r ok (.scope false body)
  have after := nestedScopes (save r) (validSave _ ok) body
  obtain ⟨tail,more⟩ := after.suffix
  exact ⟨before.run.trans after.run.symm,tail,by simp only [copyRun,Bool.false_eq_true,↓reduceIte,more]; simp [save]⟩

end Ghost.VMCalls

#print axioms Ghost.VMCalls.snapshotProject
#print axioms Ghost.VMCalls.nestedScopes
#print axioms Ghost.VMCalls.restoreParent
#print axioms Ghost.VMCalls.keepChild
