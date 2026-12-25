import RevisionSearch
import UndoProofs

namespace Ghost.Rollback

-- The RIPEMD exception is a separate increment, not a journal entry.
-- It commutes with replay, hence remains visible after any rollback.
def mark (j : Journal) (a : Nat) : Journal := { j with ledger := dirty j.ledger a }

theorem retainDirty (l : Ledger) (a : Nat) (e : Entry) :
    unrecord (dirty l a) e = dirty (unrecord l e) a := by
  cases hd : dirtied e with
  | none => simp [unrecord, dirty, hd]
  | some b =>
    simp only [unrecord, dirty, hd, Ledger.mk.injEq, true_and]
    funext q
    by_cases hab : a = b
    · subst b
      by_cases hq : q = a <;> simp [put, hq]
    · have hba := Ne.symm hab
      by_cases hq : q = a <;> by_cases hq' : q = b <;> simp [put, hq, hq', hab, hba] <;> grind

theorem retainDirtyBatch (l : Ledger) (a : Nat) (entries : List Entry) :
    entries.foldl unrecord (dirty l a) = dirty (entries.foldl unrecord l) a := by
  induction entries generalizing l with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, List.foldl_cons, retainDirty, ih]

theorem explicitDirtySurvives (j : Journal) (a k : Nat) :
    rewind (mark j a) k = mark (rewind j k) a := by
  simp only [rewindSuffix, mark, retainDirtyBatch]

inductive Action where
  | edit (x : Edit)
  | explicitDirty (a : Nat)
  | save
  | restore (id : Nat)
  | clearJournal

def step (s : Database) : Action → Option Database
  | .edit x => some { s with journal := applyEdit s.journal x }
  | .explicitDirty a => some { s with journal := mark s.journal a }
  | .save => some (snapshot s).2
  | .restore id => revert s id
  | .clearJournal => some (clear s)

-- Independent reference. Snapshotting keeps a complete value rather than
-- just an index. Restoring uses equality lookup and returns that value,
-- without binary search, journal replay or slice indices.
structure Copy where
  id : Nat
  saved : Journal

structure Reference where
  current : Journal
  live : List Copy
  next : Nat

def Copy.pos (c : Copy) : Revision := ⟨c.id, c.saved.entries.length⟩

def Copy.inc (a : Nat) (c : Copy) : Copy := { c with saved := mark c.saved a }

def project (r : Reference) : Database :=
  ⟨r.current, r.live.map Copy.pos, r.next⟩

def direct (r : Reference) : Action → Option Reference
  | .edit x => some { r with current := applyEdit r.current x }
  | .explicitDirty a =>
    some { r with current := mark r.current a, live := r.live.map (Copy.inc a) }
  | .save => some ⟨r.current, r.live ++ [⟨r.next, r.current⟩], r.next + 1⟩
  | .restore id =>
    (r.live.find? (fun c => c.id == id)).map fun c =>
      ⟨c.saved, r.live.takeWhile (fun d => !(d.id == id)), r.next⟩
  | .clearJournal =>
    let j := r.current
    let start := if j.entries.isEmpty then j else
      { ledger := { view := { j.ledger.view with refund := 0 } } : Journal }
    some ⟨start, [], r.next⟩

def Prior (a b : Copy) : Prop :=
  a.id < b.id ∧ a.saved.entries.length ≤ b.saved.entries.length ∧
    rewind b.saved a.saved.entries.length = a.saved

def Valid (r : Reference) : Prop :=
  r.live.Pairwise Prior ∧ ∀ c ∈ r.live, Prior c ⟨r.next, r.current⟩

theorem validStart (j : Journal) (n : Nat) : Valid ⟨j, [], n⟩ := by simp [Valid]

theorem validEdit (r : Reference) (h : Valid r) (x : Edit) :
    Valid { r with current := applyEdit r.current x } := by
  refine ⟨h.1, fun c hc => ?_⟩
  obtain ⟨fresh, bound, ok⟩ := h.2 c hc
  exact ⟨fresh, Nat.le_trans bound (editLength _ _), (rewindEdit _ x _ bound).trans ok⟩

theorem markPrior (a : Nat) (x y : Copy) (h : Prior x y) :
    Prior (x.inc a) (y.inc a) := by
  refine ⟨h.1, h.2.1, ?_⟩
  change rewind (mark y.saved a) x.saved.entries.length = mark x.saved a
  rw [explicitDirtySurvives, h.2.2]

theorem validMark (r : Reference) (h : Valid r) (a : Nat) :
    Valid { r with current := mark r.current a, live := r.live.map (Copy.inc a) } := by
  constructor
  · exact List.pairwise_map.mpr (h.1.imp (fun p => markPrior a _ _ p))
  · intro c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    exact markPrior a _ _ (h.2 b hb)

theorem validSave (r : Reference) (h : Valid r) :
    Valid ⟨r.current, r.live ++ [⟨r.next, r.current⟩], r.next + 1⟩ := by
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨h.1, by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst b
    exact h.2 a ha
  · intro c hc
    rcases List.mem_append.mp hc with old | new
    · obtain ⟨fresh, rest⟩ := h.2 c old
      exact ⟨Nat.lt_succ_of_lt fresh, rest⟩
    · rw [List.mem_singleton] at new
      subst c
      exact ⟨Nat.lt_succ_self _, Nat.le_refl _, rewindHere _⟩

theorem restoreCopy (r : Reference) (h : Valid r) (early : List Copy) (c : Copy)
    (late : List Copy) (layout : r.live = early ++ c :: late) :
    revert (project r) c.id = some (project ⟨c.saved, early, r.next⟩) ∧
    Valid ⟨c.saved, early, r.next⟩ := by
  have sorted := h.1
  rw [layout, List.pairwise_append, List.pairwise_cons] at sorted
  have earlier : ∀ b ∈ early, Prior b c := fun b hb => sorted.2.2 b hb c (by simp)
  have later := sorted.2.1.1
  have live := h.2 c (by rw [layout]; simp)
  have hit := revertLive (project r) (early.map Copy.pos) c.pos (late.map Copy.pos)
    (by simp [project, layout])
    (by
      intro rev hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
      exact (earlier b hb).1)
    (by
      intro rev hr
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
      exact (later b hb).1)
  constructor
  · change revert (project r) c.pos.id = _
    rw [hit]
    change some (Database.mk (rewind r.current c.saved.entries.length)
      (early.map Copy.pos) r.next) = _
    rw [show rewind r.current c.saved.entries.length = c.saved from live.2.2]
    rfl
  · refine ⟨sorted.1, fun b hb => ?_⟩
    have p := earlier b hb
    exact ⟨Nat.lt_trans p.1 live.1, p.2⟩

theorem refineStep (r : Reference) (h : Valid r) (x : Action) :
    step (project r) x = (direct r x).map project ∧
      ∀ r', direct r x = some r' → Valid r' := by
  cases x with
  | edit x => exact ⟨rfl, fun _ e => (Option.some.inj e) ▸ validEdit r h x⟩
  | explicitDirty a =>
    refine ⟨?_, fun _ e => (Option.some.inj e) ▸ validMark r h a⟩
    simp [step, direct, project, List.map_map, show Copy.pos ∘ Copy.inc a = Copy.pos by rfl]
  | save =>
    refine ⟨?_, fun _ e => (Option.some.inj e) ▸ validSave r h⟩
    simp [step, direct, project, snapshot, Copy.pos]
  | clearJournal =>
    constructor
    · cases he : r.current.entries <;> simp [step, direct, project, clear, he]
    · intro r' hr
      simp only [direct, Option.some.injEq] at hr
      subst r'
      exact validStart _ _
  | restore id =>
    cases found : r.live.find? (fun c => c.id == id) with
    | none =>
      have missing : ∀ rev ∈ (project r).validRevisions, rev.id ≠ id := by
        intro rev hr
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
        simpa [Copy.pos] using List.find?_eq_none.mp found b hb
      simp [direct, step, found, revertMissing _ _ missing]
    | some c =>
      obtain ⟨eq, early, late, layout, before⟩ := List.find?_eq_some_iff_append.mp found
      have he := restoreCopy r h early c late layout
      have take : r.live.takeWhile (fun d => !(d.id == id)) = early := by
        rw [layout, List.takeWhile_append_of_pos before]
        simp [eq]
      have hcid : c.id = id := by simpa using eq
      rw [hcid] at he
      simp only [direct, found, Option.map_some, take, step, Option.some.injEq]
      exact ⟨he.1, fun _ e => e ▸ he.2⟩

def run {α : Type} (advance : α → Action → Option α) (s : α) : List Action → Option α
  | [] => some s
  | x :: xs => (advance s x).bind fun t => run advance t xs

-- For any interleaving of operations, every successful result and every
-- invalid revision agrees with full copies, including surviving snapshots.
theorem refineTrace (xs : List Action) (r : Reference) (h : Valid r) :
    run step (project r) xs = (run direct r xs).map project := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    rw [run, run, (refineStep r h x).1]
    cases hstep : direct r x with
    | none => rfl
    | some next => exact ih next ((refineStep r h x).2 next hstep)

theorem snapshotIsolation (xs : List Action) (j : Journal) (n : Nat) :
    run step ⟨j, [], n⟩ xs = (run direct ⟨j, [], n⟩ xs).map project :=
  refineTrace xs _ (validStart j n)

end Ghost.Rollback

#print axioms Ghost.Rollback.retainDirty
#print axioms Ghost.Rollback.retainDirtyBatch
#print axioms Ghost.Rollback.explicitDirtySurvives
#print axioms Ghost.Rollback.validStart
#print axioms Ghost.Rollback.validEdit
#print axioms Ghost.Rollback.markPrior
#print axioms Ghost.Rollback.validMark
#print axioms Ghost.Rollback.validSave
#print axioms Ghost.Rollback.restoreCopy
#print axioms Ghost.Rollback.refineStep
#print axioms Ghost.Rollback.refineTrace
#print axioms Ghost.Rollback.snapshotIsolation
