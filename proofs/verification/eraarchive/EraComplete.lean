import EraReplay

namespace Ghost.EraArchive
open Ghost.ReceiptImport

-- IO observations are independent of the schedule. In particular the
-- current snap hash is read back after each nonempty write.
def Success (ins : List Input) (ops : List Attempt) :=
  ops.map Attempt.chunk = files (groups ins) ∧
    ∀ a ∈ ops, DistinctOnStop a ∧ Accepted a

theorem scheduleDone (c : Cursor) (ins : List Input) (ops : List Attempt)
    (ok : sequence 0 c ins) (writes : Success ins ops) :
    ∀ a ∈ ops, Prepared a := by
  intro a ha
  have placed : a.chunk ∈ files (groups ins) := by
    rw [← writes.1]
    exact List.mem_map.mpr ⟨_, ha, rfl⟩
  exact ⟨filesProper _ _ placed, fileValid _ _ (eachFile _ _ _ ok) placed, writes.2 _ ha⟩

theorem dataExact (ins : List Input) (ops : List Attempt) (writes : Success ins ops) :
    dataRows ops = payload (groups ins).flatten := by
  have eq := allPayloads (groups ins)
  rw [← writes.1, List.map_map] at eq
  exact eq

theorem restore (c : Cursor) (ins : List Input) (ops : List Attempt)
    (ok : sequence 0 c ins) (writes : Success ins ops) :
    archive (logs ops) = initialSeed ops ++ payload (groups ins).flatten ∧
    syncs (logs ops) = (files (groups ins)).length ∧
    (∀ a ∈ ops, ignored (stored a.call a.chunk).actions = [] ∧
      committed (stored a.call a.chunk).actions = [] ∧
      published (stored a.call a.chunk).actions = tips (payload a.chunk)) := by
  have all := scheduleDone c ins ops ok writes
  have actual := dataExact ins ops writes
  have sorted := increasing _ _ _ (entireSequence _ _ _ ok).1
  have positive := allPositive ins
  rw [← actual] at sorted positive
  refine ⟨?_, ?_, ?_⟩
  · rw [singleSeed _ all sorted positive, actual]
  · rw [syncTotal _ all, ← writes.1, List.length_map]
  · intro a ha
    exact (storedPairs a.call _ (all _ ha).2.1 (callDone _ (all _ ha))).2

theorem exactSyncCount (c : Cursor) (ins : List Input) (ops : List Attempt)
    (ok : sequence 0 c ins) (writes : Success ins ops)
    (small : ∀ a ∈ ins, ∀ e ∈ records a.rows, e.bytes ≤ 65535) :
    syncs (logs ops) = (ins.map (fun a => ((records a.rows).length + 127) / 128)).sum := by
  rw [(restore c ins ops ok writes).2.1, fileCount]
  · simp [groups, Function.comp_def]
  · intro xs hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact small _ ha

theorem seededOnce (ops : List Attempt) :
    initialSeed ops = [] ∨ ∃ a ∈ ops, initialSeed ops = [(a.call.ancient.genesis, [])] := by
  cases ops with
  | nil => exact Or.inl rfl
  | cons a rest =>
    simp only [initialSeed, seedOf]
    cases payload a.chunk with
    | nil => exact Or.inl rfl
    | cons p ps =>
      rw [genesisPrefix]
      split
      · exact Or.inr ⟨a, List.mem_cons_self, rfl⟩
      · exact Or.inl rfl

theorem emittedNonempty (c : Cursor) (ins : List Input) (ops : List Attempt)
    (ok : sequence 0 c ins) (writes : Success ins ops) :
    (ops = [] ↔ (groups ins).flatten = []) := by
  constructor
  · intro empty
    have actual := dataExact ins ops writes
    simpa [empty, dataRows, payload] using actual.symm
  · intro empty
    have data := dataExact ins ops writes
    rw [empty] at data
    cases ops with
    | nil => rfl
    | cons a as =>
      have ne := (scheduleDone _ _ _ ok writes a List.mem_cons_self).1.1
      simp [dataRows, payload, ne] at data

#print axioms scheduleDone
#print axioms dataExact
#print axioms restore
#print axioms exactSyncCount
#print axioms seededOnce
#print axioms emittedNonempty

end Ghost.EraArchive
