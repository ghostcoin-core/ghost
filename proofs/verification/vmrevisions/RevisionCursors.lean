import RevisionModel

namespace Ghost.VMRevisions

open Ghost.VMStateful (Request Run deliver nested through childCredit)
open Ghost.VMShared (base passiveAccount noRevision SingleCall layout revisions)
open Ghost.VMCalls (Work copyRun save warm)
open Ghost.Rollback (Reference project Copy)

variable {d : Request} {tr : Run}

-- A restored snapshot brings back its old entries and live revisions.
-- The next identifier remains beyond the newly consumed one.
def restore (saved : Reference) (next : Nat) : Reference := {saved with next}

theorem dispatched (run : d.Entered) (r : Reference) (tr : Run) :
    back d r tr = if tr.middle.halt.why.success then attempt d r tr
      else restore (charged d r tr) (attempt d r tr).next := by
  by_cases success : tr.middle.halt.why.success
  · rw [if_pos success,back,through,copyRun,VMStateful.passedView run success]
    rfl
  · have err := mt (childCredit tr.middle).2.mp success
    rw [if_neg success]
    simp only [back,through,nested,run.entered,VMCalls.effects,VMCalls.snapshots,VMCalls.rollback,
      decide_eq_true err,↓reduceIte]
    rfl

theorem finished (d : Request) (r : Reference) (tr : Run) :
    completed d r tr = if tr.last.halt.why.success then ending d r tr
      else restore r (ending d r tr).next := by
  rw [completed,VMStateful.transaction]
  cases tr.last.halt.why.success <;> rfl

theorem before (one : SingleCall tr) (d : Request) (r : Reference) :
    (charged d r tr).live = (save r).live ∧ (charged d r tr).next = r.next + 1 :=
  noRevision (save r) one.early

theorem setup (d : Request) (r : Reference) (tr : Run) :
    (entered d r tr).live = (save (charged d r tr)).live ∧
    (entered d r tr).next = (charged d r tr).next + 1 := by
  exact noRevision (save (charged d r tr))
    (show VMShared.localOnly (deliver d base passiveAccount) by unfold deliver; split <;> rfl)

theorem inner (one : SingleCall tr) (d : Request) (r : Reference) :
    (attempt d r tr).live = (save (charged d r tr)).live ∧
    (attempt d r tr).next = r.next + 2 := by
  obtain ⟨live,next⟩ := noRevision (entered d r tr) one.child
  obtain ⟨kept,advanced⟩ := setup d r tr
  exact ⟨live.trans kept,next.trans (advanced.trans (congrArg Nat.succ (before one d r).2))⟩

theorem returned (run : d.Entered) (one : SingleCall tr) (r : Reference) :
    (back d r tr).live =
      (if tr.middle.halt.why.success then (save (charged d r tr)).live else (save r).live) ∧
    (back d r tr).next = r.next + 2 := by
  rw [dispatched run]
  split
  · exact inner one d r
  · exact ⟨(before one d r).1,(inner one d r).2⟩

theorem final (run : d.Entered) (one : SingleCall tr) (r : Reference) :
    (completed d r tr).live = (if tr.last.halt.why.success then (back d r tr).live else r.live) ∧
    (completed d r tr).next = r.next + 2 := by
  have endTx := noRevision (back d r tr) one.later
  have next := endTx.2.trans (returned run one r).2
  rw [finished]
  split
  · exact ⟨endTx.1,next⟩
  · exact ⟨rfl,next⟩

-- Record the actual absolute offset that would be passed to the
-- descending StateDB undo loop, even if the target was already warm.
theorem cursors (run : d.Entered) (one : SingleCall tr) (r : Reference) :
    let s := series d r tr
    let positions := (state d r).indices
    let outer := positions ++ [r.current.entries.length]
    let both := outer ++ [s.charged.entries.length]
    s.initial.indices = outer ∧ s.charged.indices = outer ∧
    s.entering.indices = both ∧ s.attempted.indices = both ∧
    s.returned.indices = (if tr.middle.halt.why.success then both else outer) ∧
    s.finishing.indices = s.returned.indices ∧
    s.final.indices = (if tr.last.halt.why.success then s.returned.indices else positions) := by
  have tail : (ending d r tr).live = (back d r tr).live := (noRevision (back d r tr) one.later).1
  simp only [series,state,snapshot,project,tail,(setup d r tr).1,(inner one d r).1,
    (final run one r).1,(returned run one r).1,(before one d r).1,List.length_map]
  cases tr.last.halt.why.success <;> cases tr.middle.halt.why.success <;>
    simp [save,(before one d r).1,Function.comp_def,Copy.pos]

theorem identifiers (run : d.Entered) (one : SingleCall tr) (r : Reference) :
    let initial := revisions (project r)
    let s := series d r tr
    s.entering.ids = layout initial true true ∧
    s.attempted.ids = s.entering.ids ∧
    s.returned.ids = layout initial true tr.middle.halt.why.success ∧
    s.finishing.ids = s.returned.ids ∧
    s.final.ids = layout initial tr.last.halt.why.success tr.middle.halt.why.success := by
  have tail : (ending d r tr).live = (back d r tr).live ∧
      (ending d r tr).next = (back d r tr).next := noRevision (back d r tr) one.later
  simp only [series,state,snapshot,revisions,project,layout,tail.1,tail.2,(setup d r tr).1,
    (setup d r tr).2,(inner one d r).1,(inner one d r).2,(final run one r).1,(final run one r).2,
    (returned run one r).1,(returned run one r).2,(before one d r).2]
  cases tr.last.halt.why.success <;> cases tr.middle.halt.why.success <;>
    simp [save,(before one d r).1,(before one d r).2,Function.comp_def,Copy.pos]

open Ghost.Rollback (Database Entry Journal View Ledger Edit dirtied record unrecord put applyEdit
  rewind replayPrefix revert)
open Ghost.VMCalls (Work execute)

-- Ordinary journaled execution. Explicit dirty marks outside the journal
-- are excluded, but all entry constructors and all nested scopes are covered.
def mass (es : List Entry) (a : Nat) : Int :=
  (es.filter (fun e => decide (dirtied e = some a))).length

def Counted (j : Journal) : Prop := ∀ a, j.ledger.dirties a = mass j.entries a

theorem massAppend (xs ys : List Entry) (a : Nat) :
    mass (xs ++ ys) a = mass xs a + mass ys a := by
  simp [mass]

theorem massOne (e : Entry) (a : Nat) :
    mass [e] a = if dirtied e = some a then 1 else 0 := by
  by_cases h : dirtied e = some a <;> simp [h,mass]

theorem recorded {j : Journal} (ok : Counted j) (e : Entry) (v : View) :
    Counted (record j e v) := by
  unfold Counted at ok
  intro a
  cases h : dirtied e with
  | none => simp [record,h,massAppend,massOne,ok]
  | some b =>
    by_cases eq : a = b
    · subst a; simp [record,h,massAppend,massOne,put,ok]
    · simp [record,h,massAppend,massOne,put,ok,eq,Ne.symm eq]

theorem edited {j : Journal} (ok : Counted j) (x : Edit) : Counted (applyEdit j x) := by
  unfold applyEdit
  split
  · exact ok
  · exact recorded ok _ _

theorem unrecorded (l : Ledger) (e : Entry) (a : Nat) :
    (unrecord l e).dirties a + mass [e] a = l.dirties a := by
  cases h : dirtied e with
  | none => simp [unrecord,h,massOne]
  | some b =>
    by_cases eq : a = b
    · subst a; simp [unrecord,h,massOne,put]
    · simp [unrecord,h,massOne,put,eq,Ne.symm eq]

theorem reversed (l : Ledger) (xs : List Entry) (a : Nat) :
    (xs.reverse.foldl unrecord l).dirties a + mass xs a = l.dirties a := by
  induction xs with
  | nil => simp [mass]
  | cons e xs ih =>
    have split : mass (e :: xs) a = mass [e] a + mass xs a := massAppend [e] xs a
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,split,
      ← Int.add_assoc,unrecorded]
    exact ih

theorem rewound {j : Journal} (ok : Counted j) (cut : Nat) : Counted (rewind j cut) := by
  intro a
  unfold rewind
  rw [replayPrefix _ _ _ _ (Nat.le_refl _),List.take_length]
  change ((j.entries.drop cut).reverse.foldl unrecord j.ledger).dirties a = mass (j.entries.take cut) a
  have split := massAppend (j.entries.take cut) (j.entries.drop cut) a
  rw [List.take_append_drop] at split
  have compare := (reversed j.ledger (j.entries.drop cut) a).trans ((ok a).trans split)
  omega

theorem rolledBack {s t : Database} (ok : Counted s.journal) {id : Nat}
    (back : revert s id = some t) : Counted t.journal := by
  unfold revert at back
  dsimp only at back
  split at back
  · contradiction
  · cases back; exact rewound ok _

theorem counted {s t : Database} (ok : Counted s.journal) {w : Work}
    (ran : execute s w = some t) : Counted t.journal := by
  induction w generalizing s t with
  | skip => cases ran; exact ok
  | edit x => cases ran; exact edited ok x
  | pair x y left right =>
    obtain ⟨mid,first,last⟩ := Option.bind_eq_some_iff.mp ran
    exact right (left ok first) last
  | scope failed w ih =>
    obtain ⟨mid,first,last⟩ := Option.bind_eq_some_iff.mp ran
    have countedMid := ih (s := (Rollback.snapshot s).2) ok first
    split at last
    · exact rolledBack countedMid last
    · cases last; exact countedMid

end Ghost.VMRevisions

#print axioms Ghost.VMRevisions.dispatched
#print axioms Ghost.VMRevisions.finished
#print axioms Ghost.VMRevisions.before
#print axioms Ghost.VMRevisions.setup
#print axioms Ghost.VMRevisions.inner
#print axioms Ghost.VMRevisions.returned
#print axioms Ghost.VMRevisions.final
#print axioms Ghost.VMRevisions.cursors
#print axioms Ghost.VMRevisions.identifiers
#print axioms Ghost.VMRevisions.massAppend
#print axioms Ghost.VMRevisions.massOne
#print axioms Ghost.VMRevisions.recorded
#print axioms Ghost.VMRevisions.edited
#print axioms Ghost.VMRevisions.unrecorded
#print axioms Ghost.VMRevisions.reversed
#print axioms Ghost.VMRevisions.rewound
#print axioms Ghost.VMRevisions.rolledBack
#print axioms Ghost.VMRevisions.counted
