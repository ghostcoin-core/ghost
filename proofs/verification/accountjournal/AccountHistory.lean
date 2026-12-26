import AccountWrites

namespace Ghost.AccountJournal

open Ghost.Rollback (bisectRange search searchLive)

theorem restoreEarlier (s : DB) (early : List Revision) (r : Revision)
    (later : List Revision) (prior : Journal)
    (layout : s.live = early ++ r :: later)
    (lower : ∀ x ∈ early, x.id < r.id) (upper : ∀ x ∈ later, r.id < x.id)
    (index : r.journalIndex = prior.entries.length)
    (added : Extension prior s.current.journal) :
    nodeRevert s r.id = some ⟨⟨prior,s.current.extra⟩,early,s.nextId⟩ := by
  unfold nodeRevert
  rw [layout, searchLive early r later lower upper]
  simp [index,added.restore]

theorem absentId (s : DB) (id : Nat) (missing : ∀ r ∈ s.live, r.id ≠ id) :
    nodeRevert s id = none := by
  let f := fun i : Nat => decide ((s.live[i]?.getD default).id ≥ id)
  let i := search s.live.length f
  have bound : i ≤ s.live.length := (bisectRange f _ 0 _ (Nat.zero_le _)).2
  have stop : (i == s.live.length || (s.live[i]?.getD default).id != id) = true := by
    by_cases eq : i = s.live.length
    · simp [eq]
    have within : i < s.live.length := by omega
    rw [List.getElem?_eq_getElem within, Option.getD_some]
    simp [missing _ (List.getElem_mem within)]
  exact if_pos stop

def execute (s : DB) (ops : List Op) := {s with current := writes s.current ops}

theorem snapshotWrites (s : DB) (ops : List Op)
    (fresh : ∀ x ∈ s.live, x.id < s.nextId) :
    let (id, saved) := nodeSnapshot s
    let after := execute saved ops
    nodeRevert after id =
      some ⟨⟨s.current.journal,after.current.extra⟩,s.live,s.nextId + 1⟩ := by
  exact restoreEarlier (execute (nodeSnapshot s).2 ops) s.live
    ⟨s.nextId,s.current.journal.entries.length⟩ [] s.current.journal
    rfl fresh (by simp) rfl (writesReversible _ _)

-- Keep actual journals for the reference snapshots. The executable path
-- keeps only revision positions and replays the inverse changes instead.
structure Saved where
  id : Nat
  value : Journal

structure Copies where
  current : Work
  saved : List Saved
  nextId : Nat

def Saved.position (s : Saved) : Revision := ⟨s.id,s.value.entries.length⟩

def project (c : Copies) : DB := ⟨c.current,c.saved.map Saved.position,c.nextId⟩

def older (a b : Saved) := a.id < b.id ∧ Extension a.value b.value

def valid (c : Copies) := c.saved.Pairwise older ∧
  ∀ e ∈ c.saved, older e ⟨c.nextId,c.current.journal⟩

def direct (c : Copies) : Command → Option Copies
  | .write op => some {c with current := nodeWrite c.current op}
  | .save => some ⟨c.current,c.saved ++ [⟨c.nextId,c.current.journal⟩],c.nextId+1⟩
  | .restore id =>
    (c.saved.find? (fun e => e.id == id)).map fun e =>
      ⟨⟨e.value,c.current.extra⟩, c.saved.takeWhile (fun b => !(b.id == id)), c.nextId⟩
  | .finalise prune => some ⟨nodeFinal c.current prune,[],c.nextId⟩

theorem startValid (w : Work) (n : Nat) : valid ⟨w,[],n⟩ := by simp [valid]

theorem saveValid (c : Copies) (ok : valid c) :
    valid ⟨c.current,c.saved ++ [⟨c.nextId,c.current.journal⟩],c.nextId+1⟩ := by
  constructor
  · simpa [List.pairwise_append] using ok
  intro b mem
  rcases List.mem_append.mp mem with mem | one
  · exact ⟨Nat.lt_succ_of_lt (ok.2 b mem).1, (ok.2 b mem).2⟩
  obtain rfl := List.mem_singleton.mp one
  exact ⟨Nat.lt_succ_self _, .refl _⟩

theorem writeValid (c : Copies) (ok : valid c) (op : Op) :
    valid {c with current := nodeWrite c.current op} :=
  ⟨ok.1,fun b mem => ⟨(ok.2 b mem).1,(ok.2 b mem).2.trans (writeReversible _ _)⟩⟩

theorem restoreSaved (c : Copies) (ok : valid c) (early : List Saved) (target : Saved)
    (late : List Saved) (layout : c.saved = early ++ target :: late) :
    let restored := Copies.mk ⟨target.value,c.current.extra⟩ early c.nextId
    nodeRevert (project c) target.id = some (project restored) ∧ valid restored := by
  have sorted := ok.1
  rw [layout,List.pairwise_append,List.pairwise_cons] at sorted
  have lower : ∀ b ∈ early, older b target := fun b mem => sorted.2.2 b mem _ (by simp)
  have prior := ok.2 target (by rw [layout]; simp)
  refine ⟨?_, sorted.1, fun b mem => ?_⟩
  · exact restoreEarlier (project c) (early.map Saved.position) target.position
      (late.map Saved.position) target.value (by simp [project,layout])
      (by
        intro rev mem
        obtain ⟨b,h,rfl⟩ := List.mem_map.mp mem
        exact (lower b h).1)
      (by
        intro rev mem
        obtain ⟨b,h,rfl⟩ := List.mem_map.mp mem
        exact (sorted.2.1.1 b h).1)
      rfl prior.2
  · exact ⟨Nat.lt_trans (lower b mem).1 prior.1, (lower b mem).2⟩

theorem oneCommand (c : Copies) (ok : valid c) (x : Command) :
    nodeStep (project c) x = (direct c x).map project ∧
    ∀ out, direct c x = some out → valid out := by
  cases x with
  | write op => exact ⟨rfl,fun _ h => (Option.some.inj h) ▸ writeValid c ok op⟩
  | save =>
    refine ⟨?_,fun _ h => (Option.some.inj h) ▸ saveValid c ok⟩
    simp [nodeStep,project,direct,nodeSnapshot,Saved.position]
  | finalise prune =>
    exact ⟨rfl, fun _ h => (Option.some.inj h) ▸ startValid _ _⟩
  | restore id =>
    cases found : c.saved.find? (fun e => e.id == id) with
    | none =>
      have missing : ∀ r ∈ (project c).live, r.id ≠ id := by
        intro r mem
        obtain ⟨e,h,rfl⟩ := List.mem_map.mp mem
        simpa [Saved.position] using List.find?_eq_none.mp found e h
      simp [nodeStep, direct, found, absentId _ _ missing]
    | some e =>
      obtain ⟨eq,early,late,layout,before⟩ := List.find?_eq_some_iff_append.mp found
      have hit := restoreSaved c ok early e late layout
      have take : c.saved.takeWhile (fun b => !(b.id == id)) = early := by
        rw [layout,List.takeWhile_append_of_pos before]
        simp [eq]
      have matchId : e.id = id := by simpa using eq
      rw [matchId] at hit
      simp only [direct,found,Option.map_some,take,nodeStep,Option.some.injEq]
      exact ⟨hit.1, fun _ h => h ▸ hit.2⟩

def run {α : Type} (step : α → Command → Option α) (s : α) : List Command → Option α
  | [] => some s
  | x :: xs => (step s x).bind fun next => run step next xs

theorem history (c : Copies) (ok : valid c) (xs : List Command) :
    run nodeStep (project c) xs = (run direct c xs).map project := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [run,run,(oneCommand c ok x).1]
    cases result : direct c x with
    | none => rfl
    | some out => exact ih out ((oneCommand c ok x).2 out result)

theorem accountIsolation (w : Work) (n : Nat) (xs : List Command) :
    run nodeStep ⟨w,[],n⟩ xs = (run direct ⟨w,[],n⟩ xs).map project :=
  history _ (startValid _ _) xs

end Ghost.AccountJournal

#print axioms Ghost.AccountJournal.restoreEarlier
#print axioms Ghost.AccountJournal.absentId
#print axioms Ghost.AccountJournal.snapshotWrites
#print axioms Ghost.AccountJournal.startValid
#print axioms Ghost.AccountJournal.saveValid
#print axioms Ghost.AccountJournal.writeValid
#print axioms Ghost.AccountJournal.restoreSaved
#print axioms Ghost.AccountJournal.oneCommand
#print axioms Ghost.AccountJournal.history
#print axioms Ghost.AccountJournal.accountIsolation
