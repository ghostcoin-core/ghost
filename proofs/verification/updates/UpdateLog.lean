import SavedFloor

namespace Ghost.Updates

structure Decision where
  pin : Option Nat
  time : Nat
  scheduled : Bool
  program : Release
  matching : Bool
  cut : Cut
  deriving DecidableEq, Repr

def eligible (e : Evidence) (s : State) (a : Decision) :=
  ready e a.pin a.time s a.scheduled a.program a.matching

def commit (e : Evidence) (s : State) (a : Decision) :=
  if eligible e s a then publish s (receipt e a.program) a.cut else s

def runs (e : Evidence) (s : State) (a : Decision) :=
  eligible e s a && decide (a.cut = .active)

def finish (e : Evidence) (s : State) (as : List Decision) := as.foldl (commit e) s

/-- An activation in a serialized execution. The time is the time of
    the final approval check. No assumption about time between calls. -/
def log (e : Evidence) (s : State) : List Decision → List Decision
  | [] => []
  | a :: tail =>
    let later := log e (commit e s a) tail
    if runs e s a then a :: later else later

variable {e : Evidence} {s : State} {a b : Decision} {xs : List Decision}

theorem rejected (bad : eligible e s a = false) : commit e s a = s ∧ runs e s a = false := by
  simp [commit,runs,bad]

theorem advances (e : Evidence) (s : State) (a : Decision) : Progress s (commit e s a) := by
  unfold commit
  split
  next h => exact interrupted (authorized h).2.2.1 a.cut
  next => exact unchanged s

theorem monotone (e : Evidence) (s : State) (xs : List Decision) : Progress s (finish e s xs) := by
  induction xs generalizing s with
  | nil => exact unchanged _
  | cons a _ ih => exact through (advances e s a) (ih _)

theorem splitLog (e : Evidence) (s : State) (xs ys : List Decision) :
    log e s (xs ++ ys) = log e s xs ++ log e (finish e s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append,log,ih,finish,List.foldl_cons]
    split <;> rfl

theorem recorded (h : runs e s a = true) :
    (commit e s a).approval = some (receipt e a.program) ∧
    minimum (commit e s a) = a.program.build := by
  simp only [runs,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [commit,if_pos h.1,h.2]
  exact afterSave (authorized h.1).2.2.1 (by intro k; contradiction)

theorem located (h : a ∈ log e s xs) :
    ∃ pre post, xs = pre ++ a :: post ∧ runs e (finish e s pre) a = true := by
  induction xs generalizing s with
  | nil => contradiction
  | cons b rest ih =>
    simp only [log] at h
    by_cases go : runs e s b = true
    · rw [if_pos go,List.mem_cons] at h
      rcases h with rfl|later
      · exact ⟨[],rest,rfl,go⟩
      obtain ⟨pre,post,eq,v⟩ := ih later
      exact ⟨b::pre,post,by rw [eq,List.cons_append],v⟩
    · rw [if_neg go] at h
      obtain ⟨pre,post,eq,v⟩ := ih h
      exact ⟨b::pre,post,by rw [eq,List.cons_append],v⟩

theorem authenticRun (h : a ∈ log e s xs) :
    authentic e a.pin a.time a.program = true ∧ a.matching = true ∧ a.cut = .active ∧
    e.archive a.program.signer a.program.asset = true ∧
    e.pinnedAsset a.program.installer a.program.asset = true := by
  obtain ⟨_,_,_,hit⟩ := located h
  simp only [runs,Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨sig,matchBody,_,asset⟩ := authorized hit.1
  exact ⟨sig,matchBody,hit.2,asset⟩

theorem anchored {r : Record} (start : s.approval = some r) (h : a ∈ log e s xs) :
    a.program.root = r.root ∧ minimum s ≤ a.program.build ∧
    (a.program.build = r.build → receipt e a.program = r) := by
  obtain ⟨pre,_,_,hit⟩ := located h
  have progress := through (monotone e s pre) (advances e _ a)
  obtain ⟨stored,value⟩ := recorded hit
  obtain ⟨b,eq,root,step⟩ := progress.2 r start
  have same := Option.some.inj (eq.symm.trans stored)
  subst b
  refine ⟨root,Nat.le_trans progress.1 (Nat.le_of_eq value),?_⟩
  intro tie
  rcases step with exact|higher
  · assumption
  · change r.build < a.program.build at higher
    omega

theorem afterFirst (h : runs e s a = true) (future : b ∈ log e (commit e s a) xs) :
    a.program.build ≤ b.program.build ∧ a.program.root = b.program.root ∧
    (a.program.build = b.program.build → e.digest a.program.installer = e.digest b.program.installer) := by
  obtain ⟨prior,eq⟩ := recorded h
  obtain ⟨root,bound,same⟩ := anchored prior future
  rw [eq] at bound
  exact ⟨bound,root.symm,fun tied => congrArg Record.digest (same tied.symm).symm⟩

theorem interruptedFloor (h : eligible e s a = true) (wrote : a.cut ≠ .before)
    {tail : List Decision} (run : b ∈ log e (commit e s a) tail) :
    a.program.build ≤ b.program.build ∧ b.program.root = a.program.root := by
  have saved := afterSave (authorized h).2.2.1 wrote
  rw [commit,if_pos h] at run
  have anchoredRun := anchored saved.1 run
  exact ⟨Nat.le_trans (Nat.le_of_eq saved.2.symm) anchoredRun.2.1,anchoredRun.1⟩

end Ghost.Updates

#print axioms Ghost.Updates.rejected
#print axioms Ghost.Updates.advances
#print axioms Ghost.Updates.monotone
#print axioms Ghost.Updates.splitLog
#print axioms Ghost.Updates.recorded
#print axioms Ghost.Updates.located
#print axioms Ghost.Updates.authenticRun
#print axioms Ghost.Updates.anchored
#print axioms Ghost.Updates.afterFirst
#print axioms Ghost.Updates.interruptedFloor
