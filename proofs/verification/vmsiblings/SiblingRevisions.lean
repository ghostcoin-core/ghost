import SiblingWarm

namespace Ghost.VMSiblings

open Ghost.VMFlow (Machine World)
open Ghost.Rollback (Reference Revision project)
open Ghost.VMCalls (Work copyRun save warm)
open Ghost.VMShared (noRevision)

def Turn.charged (x : Turn) (e : Env) (r : Reference) :=
  warm (copyRun r x.before.body) (x.site e).site.args

def Turn.attempt (x : Turn) (e : Env) (r : Reference) :=
  copyRun (save (x.charged e r)) x.child.body

def Turn.revision (x : Turn) (e : Env) (r : Reference) : List Revision :=
  if x.child.halt.why.success then [⟨r.next,(x.charged e r).current.entries.length⟩] else []

def Batch.live (e : Env) (r : Reference) : Batch → List Revision
  | .done .. => []
  | .more x rest => x.revision e r ++ live e (copyRun r (x.work e)) rest

def Batch.revisions (e : Env) (r : Reference) (tr : Batch) : List Revision :=
  (project r).validRevisions ++
    if tr.tail.halt.why.success then ⟨r.next,r.current.entries.length⟩ :: tr.live e (save r) else []

variable {e : Env} {budget : Nat} {s : Machine} {w : World} {x : Turn} {tr : Batch}

-- A completed child can only append entries to the journal that existed
-- at dispatch. A failed child drops its suffix and no earlier entries.
theorem Visit.suffix (v : Visit e budget s x) (r : Reference) :
    ∃ added, (x.attempt e r).current.entries = (x.charged e r).current.entries ++ added ∧
      (copyRun r (x.work e)).current.entries =
        (x.charged e r).current.entries ++ if x.child.halt.why.success then added else [] := by
  obtain ⟨added,same⟩ := VMRevisions.suffix (save (x.charged e r)) v.plain.2
  refine ⟨added,same,?_⟩
  rw [Turn.work,copyRun,dispatch v.run v.free]
  split
  · exact same
  · rw [List.append_nil]; rfl

theorem Visit.progress (v : Visit e budget s x) (r : Reference) :
    let charged := x.charged e r
    let attempted := x.attempt e r
    let after := copyRun r (x.work e)
    charged.live = r.live ∧ charged.next = r.next ∧
    attempted.live = r.live ++ [⟨r.next,charged.current⟩] ∧ attempted.next = r.next + 1 ∧
    (project after).validRevisions = (project r).validRevisions ++ x.revision e r ∧
    after.next = r.next + 1 := by
  have start := noRevision r v.plain.1
  have stop := noRevision (save (x.charged e r)) v.plain.2
  have before : (x.charged e r).live = r.live := start.1
  have next : (x.charged e r).next = r.next := start.2
  have live : (x.attempt e r).live = r.live ++ [⟨r.next,(x.charged e r).current⟩] := by
    rw [Turn.attempt,stop.1,save,before,next]
  have used : (x.attempt e r).next = r.next + 1 := by
    rw [Turn.attempt,stop.2,save,next]
  refine ⟨before,next,live,used,?_⟩
  have after : copyRun r (x.work e) = if x.child.halt.why.success then x.attempt e r
      else VMRevisions.restore (x.charged e r) (x.attempt e r).next :=
    dispatch v.run v.free (copyRun r x.before.body) x.child
  rw [after,Turn.revision]
  split
  · simp [project,live,used,Rollback.Copy.pos]
  · simp [project,VMRevisions.restore,before,used]

theorem Verified.progress (ran : Verified e budget s w tr) (r : Reference) :
    let after := copyRun r (tr.work e)
    (project after).validRevisions = (project r).validRevisions ++ tr.live e r ∧
    after.next = r.next + (tr.sites e).length := by
  induction ran generalizing r with
  | done _ plain =>
    obtain ⟨live,next⟩ := noRevision r plain
    simp [Batch.work,Batch.sites,Batch.live,project,live,next]
  | @more s x tail v _ ih =>
    obtain ⟨past,used⟩ := (v.progress r).2.2.2.2
    obtain ⟨live,next⟩ := ih (copyRun r (x.work e))
    simp only [Batch.work,copyRun,Batch.live,Batch.sites,List.length_cons]
    rw [live,past,next,used,List.append_assoc]
    exact ⟨rfl,by omega⟩

theorem Verified.layout (ran : Verified e budget s w tr) (r : Reference) :
    let db := project (copyRun r (tr.transaction e))
    db.validRevisions = tr.revisions e r ∧
    db.nextRevisionId = r.next + 1 + (tr.sites e).length := by
  obtain ⟨live,next⟩ := ran.progress (save r)
  have endId : (copyRun (save r) (tr.work e)).next = r.next + 1 + (tr.sites e).length := next
  cases success : tr.tail.halt.why.success
  · simp only [Batch.transaction,Batch.revisions,success,copyRun,Bool.not_false,
      Bool.false_eq_true,↓reduceIte,List.append_nil]
    exact ⟨rfl,endId⟩
  · simp only [Batch.transaction,Batch.revisions,success,copyRun,Bool.not_true,
      Bool.false_eq_true,↓reduceIte]
    rw [live]
    refine ⟨?_,endId⟩
    simp [project,save,Rollback.Copy.pos]

end Ghost.VMSiblings

#print axioms Ghost.VMSiblings.Visit.suffix
#print axioms Ghost.VMSiblings.Visit.progress
#print axioms Ghost.VMSiblings.Verified.progress
#print axioms Ghost.VMSiblings.Verified.layout
