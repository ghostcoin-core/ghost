import EraReadCost

namespace Ghost.EraArchive
open Ghost.ReceiptImport

variable {H B E : Type} (d : EraCodec.Decoding H B Block Group E) (v : Inspect)

theorem sourceCoverage (ss : List Source) (ins : List Input)
    (decoded : decodeFiles d v true ss = some ins) (f : Nat) (c : Cursor)
    (ok : sequence f c ins) :
    ss.map Source.count = ins.map (fun a => a.rows.length) ∧
    ss.map (fun s => s.calls.length) = ss.map (fun s => s.count + 1) ∧
    (∀ s ∈ ss, s.digest = true ∧ 0 < s.count ∧ s.count ≤ fileCap) := by
  induction ss generalizing ins f c with
  | nil =>
    simp [decodeFiles] at decoded
    simp [← decoded]
  | cons s ss ih =>
    rw [decodeFiles] at decoded
    obtain ⟨a, read, tail⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨rest, got, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨valid, more⟩ := ok
    obtain ⟨digest, nonzero, bound, stepsUsed⟩ := acceptedFileCount d v _ _ read _ _ valid
    have same := valid.2.2.2.2.1.trans (oneCount d v _ _ read).1
    obtain ⟨rows, calls, held⟩ := ih rest got _ _ more
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.forall_mem_cons,
      same, rows, stepsUsed, calls]
    exact ⟨rfl, rfl, ⟨digest, nonzero, bound⟩, held⟩

theorem sequenceLength (ss : List Source) (ins : List Input)
    (decoded : decodeFiles d v true ss = some ins) (f : Nat) (c : Cursor)
    (ok : sequence f c ins) : ss.length = ins.length := by
  simpa using congrArg List.length (sourceCoverage d v ss ins decoded f c ok).1

-- This characterizes completed calls only. The caller may have committed
-- an earlier prefix if a later file fails to open or decode.
theorem decodedReplay (ss : List Source) (ins : List Input) (ops : List Attempt)
    (observed : decodeFiles d v true ss = some ins)
    (c : Cursor) (ok : sequence 0 c ins) (writes : Success ins ops) :
    decodeFiles d v false ss = some ins ∧
    archive (logs ops) = initialSeed ops ++ payload (groups ins).flatten ∧
    syncs (logs ops) = (files (groups ins)).length ∧
    storageBytes true ss = 426090 * ins.length ∧
    storageBytes false ss = 426090 * (ins.map (fun a => a.rows.length)).sum := by
  obtain ⟨pairs, count, _⟩ := restore c ins ops ok writes
  have mem := sequenceCost d v _ _ observed _ _ ok
  rw [sequenceLength d v _ _ observed _ _ ok, (sourceCoverage d v _ _ observed _ _ ok).1] at mem
  rw [readerEquivalent] at observed
  exact ⟨observed, pairs, count, mem⟩

theorem noExtraReads (ss : List Source) (ins : List Input)
    (observed : decodeFiles d v true ss = some ins)
    (c : Cursor) (ok : sequence 0 c ins) :
    (ss.map (fun s => s.calls.length)).sum = (ins.map (fun a => a.rows.length)).sum + ins.length := by
  obtain ⟨rows, calls, _⟩ := sourceCoverage d v _ _ observed _ _ ok
  rw [calls, ← rows, ← sequenceLength d v _ _ observed _ _ ok]
  suffices add : ∀ inputs : List Source,
      (inputs.map (fun a => a.count + 1)).sum = (inputs.map Source.count).sum + inputs.length from add ss
  intro inputs
  induction inputs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
    omega

theorem readsFailTogether (ss : List Source) :
    decodeFiles d v true ss = none ↔ decodeFiles d v false ss = none := by
  rw [readerEquivalent]

#print axioms sourceCoverage
#print axioms sequenceLength
#print axioms decodedReplay
#print axioms noExtraReads
#print axioms readsFailTogether

end Ghost.EraArchive
