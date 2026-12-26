import PageNotes

namespace Ghost.SnapshotPages

def directHints (t : Tree) : HintInput :=
  ⟨t.kind, t.index, t.pages.flatten.map (fun n => n.payload.take tagBytes)⟩

def Tree.valid (t : Tree) :=
  t.observed = some t.root ∧ t.pages.flatten.length ≤ maxNotes ∧
  ∀ n ∈ t.pages.flatten, n.valid

theorem historyFirst (t : Tree) (missing : t.observed = none) :
    checkedHints t = .error .history := by
  simp only [checkedHints, missing]
  rfl

theorem mismatch (t : Tree) (r : Nat) (seen : t.observed = some r) (changed : r ≠ t.root) :
    checkedHints t = .error .root := by
  simp [checkedHints, seen, changed]
  rfl

theorem rejectCount (t : Tree) (same : t.observed = some t.root)
    (large : maxNotes < t.pages.flatten.length) :
    checkedHints t = .error .count := by
  simp only [checkedHints, same, ne_eq, not_true_eq_false, ↓reduceIte,
    List.length_map, gt_iff_lt, large]
  rfl

theorem checkedIff (t : Tree) :
    (∃ h, checkedHints t = .ok h) ↔
      t.observed = some t.root ∧ t.pages.flatten.length ≤ maxNotes := by
  cases observed : t.observed with
  | none => simp [historyFirst t observed]
  | some r =>
    by_cases same : r = t.root
    · subst r
      by_cases large : maxNotes < t.pages.flatten.length
      · rw [rejectCount t observed large]
        simp only [Nat.not_le.mpr large, and_false, iff_false]
        rintro ⟨_, h⟩
        contradiction
      · simp only [checkedHints, observed, ne_eq, not_true_eq_false, ↓reduceIte,
          List.length_map, gt_iff_lt, large, Nat.le_of_not_gt large, and_self, iff_true]
        exact ⟨_, rfl⟩
    · simp [mismatch t r observed same, same]

theorem hintInputs (t : Tree) (valid : t.valid) : checkedHints t = .ok (directHints t) := by
  obtain ⟨seen, small, notes⟩ := valid
  have same : (t.pages.flatten.map packed).map copiedTag =
      t.pages.flatten.map (fun n => n.payload.take tagBytes) := by
    rw [List.map_map]
    exact List.map_congr_left (fun n h => noteTag n (notes n h))
  simp only [checkedHints, seen, same, List.length_map, ne_eq, not_true_eq_false,
    gt_iff_lt, Nat.not_lt.mpr small, ↓reduceIte]
  rfl

def allHints : List Tree → Except HintError (List HintInput)
  | [] => .ok []
  | t :: ts => do
      let x ← checkedHints t
      let rest ← allHints ts
      return x :: rest

theorem hintOrder (trees : List Tree) (valid : ∀ t ∈ trees, t.valid) :
    allHints trees = .ok (trees.map directHints) := by
  induction trees with
  | nil => rfl
  | cons t ts ih =>
    rw [allHints, hintInputs t (valid t (by simp)), ih (fun x h => valid x (by simp [h]))]
    rfl

theorem abortHints (before after : List Tree) (t : Tree) (e : HintError)
    (valid : ∀ x ∈ before, x.valid) (failed : checkedHints t = .error e) :
    allHints (before ++ t :: after) = .error e := by
  induction before with
  | nil =>
    rw [List.nil_append, allHints, failed]
    rfl
  | cons x xs ih =>
    rw [List.cons_append, allHints, hintInputs x (valid x (by simp)),
        ih (fun y h => valid y (by simp [h]))]
    rfl

-- NewHintTable sees exactly the same sequence of tags and the same
-- identity. Any deterministic consumer, including bucket serialization,
-- therefore yields the same output.
theorem sameTables {α : Type} (make : HintInput → α)
    (trees : List Tree) (valid : ∀ t ∈ trees, t.valid) :
    (allHints trees).map (List.map make) = .ok ((trees.map directHints).map make) := by
  rw [hintOrder trees valid]
  rfl

def entries (h : HintInput) (bucket : Bytes → Nat) (k : Nat) :=
  h.tags.zipIdx.filter (fun e => bucket e.1 == k)

theorem splitOverflow (h : HintInput) (bucket : Bytes → Nat) (k : Nat) :
    let run := entries h bucket k
    run.take hintSlots ++ run.drop hintSlots = run ∧
    (run.drop hintSlots).length = run.length - 16 := by
  simp [hintSlots]

theorem hintPosition (t : Tree) (valid : t.valid) (bucket : Bytes → Nat) (k : Nat)
    (tag : Bytes) (i : Nat) (hit : (tag, i) ∈ entries (directHints t) bucket k) :
    i < 2^32 ∧ bucket tag = k := by
  obtain ⟨member, same⟩ := List.mem_filter.mp hit
  have bound := (List.mem_zipIdx member).2.1
  simp only [directHints, List.length_map, Nat.zero_add] at bound
  exact ⟨Nat.lt_of_lt_of_le bound valid.2.1, beq_iff_eq.mp same⟩

#print axioms historyFirst
#print axioms mismatch
#print axioms rejectCount
#print axioms checkedIff
#print axioms hintInputs
#print axioms hintOrder
#print axioms abortHints
#print axioms sameTables
#print axioms splitOverflow
#print axioms hintPosition

end Ghost.SnapshotPages
