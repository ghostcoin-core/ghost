import FiniteEdits

namespace Ghost.RootBatch
open Ghost.Opening

/-- When ready, the index head names the canonical tip in this
    observation. An invalidated store may still have physical rows. -/
structure Disk where
  blocks : List Block
  cells : Positions
  ready : Bool

def Disk.view (d : Disk) : View := ⟨d.blocks,if d.ready then some d.cells else none⟩

def install (d : Disk) (f : Fork) (edits : List Edit) (ready : Bool) : Disk :=
  ⟨f.after, run d.cells edits, ready⟩

/-- A list of row updates is staged with the head marker. A failed
    write can leave any prefix in the invalidation batch. The abort
    case also covers abandoning an entire uncommitted batch. -/
inductive Batch (d : Disk) (f : Fork) : Update → Disk → Prop
  | abandon (edits : List Edit) : Batch d f .abort d
  | invalidate (partialRows : List Edit) :
      Batch d f .invalidate (install d f partialRows false)
  | incremental {edits} (ready : d.ready = true) (covered : Planned f d.cells edits) :
      Batch d f .incremental (install d f edits true)
  | restore {pre post} (cleared : Clears d.cells pre) (filled : Replaces f.after post) :
      Batch d f .rebuildAll (install d f (pre ++ post) true)

variable {d t : Disk} {f : Fork} {mode : Update}

theorem onDisk (ok : d.view.aligned) (ready : d.ready = true) :
    d.cells = rebuild d.blocks := ok _ (by simp [Disk.view,ready])

theorem withoutHead (d : Disk) (f : Fork) (partialRows : List Edit) :
    (install d f partialRows false).view = ⟨f.after,none⟩ := rfl

theorem staysFinite (b : Batch d f mode t) (prior : Finite d.cells) : Finite t.cells := by
  cases b with
  | abandon => exact prior
  | invalidate => exact remainsFinite prior _
  | incremental => exact remainsFinite prior _
  | restore => exact remainsFinite prior _

theorem installReady (b : Batch d f mode t) (ok : d.view.aligned) (src : d.blocks = f.before)
    (applied : mode ≠ .abort) (ready : t.ready = true) :
    t.blocks = f.after ∧ t.cells = rebuild f.after := by
  cases b with
  | abandon => contradiction
  | invalidate => contradiction
  | @incremental edits trusted planned =>
    have eq := (onDisk ok trusted).trans (congrArg rebuild src)
    rw [eq] at planned
    exact ⟨rfl,by change run d.cells edits = _; rw [eq,plannedResult planned]⟩
  | restore clear fill => exact ⟨rfl,rebuiltResult clear fill⟩

theorem stagePossible (ok : d.view.aligned) (src : d.blocks = f.before) (ready : d.ready = true) :
    ∃ t, Batch d f .incremental t ∧ t.ready = true ∧ t.cells = rebuild f.after := by
  obtain ⟨edits,h⟩ := canStage f
  have eq := (onDisk ok ready).trans (congrArg rebuild src)
  rw [← eq] at h
  have b := Batch.incremental ready h
  exact ⟨_,b,rfl,(installReady b ok src (by intro e; contradiction) rfl).2⟩

theorem recover (finite : Finite d.cells) (f : Fork) :
    ∃ t, Batch d f .rebuildAll t ∧ t.ready = true ∧ t.blocks = f.after ∧
      t.cells = rebuild f.after := by
  obtain ⟨pre,clear⟩ := canClear finite
  obtain ⟨post,fill⟩ := canRestore f.after
  exact ⟨_,.restore clear fill,rfl,rfl,rebuiltResult clear fill⟩

theorem allowed (b : Batch d f mode t) (src : d.blocks = f.before) (base : 0 < f.stem.length) :
    Legal d.view f.stem f.old mode := by
  refine ⟨src,base,?_⟩
  intro m
  subst mode
  cases b with
  | incremental ready _ => exact ⟨d.cells,by simp [Disk.view,ready]⟩

theorem project (b : Batch d f mode t) (ok : d.view.aligned) (src : d.blocks = f.before)
    (base : 0 < f.stem.length) :
    t.view = d.view.replace f.stem f.old f.fresh mode := by
  have aligned := alignedAfter ok (allowed b src base) f.fresh
  cases b with
  | abandon | invalidate => rfl
  | @incremental edits trusted planned =>
    have eq := (onDisk ok trusted).trans (congrArg rebuild src)
    rw [eq] at planned
    have same : applyPlan d.view.index f.stem f.old f.fresh = rebuild f.after := aligned _ rfl
    simp only [install,Disk.view,View.replace,if_true,eq,plannedResult planned,Fork.after] at *
    rw [same]
  | restore clear fill =>
    simp only [install,Disk.view,View.replace,if_true,rebuiltResult clear fill,Fork.after]

end Ghost.RootBatch

#print axioms Ghost.RootBatch.onDisk
#print axioms Ghost.RootBatch.withoutHead
#print axioms Ghost.RootBatch.staysFinite
#print axioms Ghost.RootBatch.installReady
#print axioms Ghost.RootBatch.stagePossible
#print axioms Ghost.RootBatch.recover
#print axioms Ghost.RootBatch.allowed
#print axioms Ghost.RootBatch.project
