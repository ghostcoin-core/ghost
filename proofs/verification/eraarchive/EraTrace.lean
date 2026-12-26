import EraCompare
import EraExport
import EraStops

namespace Ghost.EraArchive

def observedParts := reexport 0 (lastHeight 0 actualFileHead maxHeight) 128

theorem observedChunks :
    observedParts.map List.length = actualWidths ∧
      observedParts.map (fun part => part.headD 0) = actualStarts := by decide

theorem observedReimport :
    (actualWidths.zipWith (fun n first =>
      ((if first = 0 then n-1 else n) + 127) / 128) actualStarts).sum = actualReplayed := by decide

theorem observedUnique :
    observedParts.flatten.Nodup ∧
      (∀ n, n ∈ observedParts.flatten ↔ n ≤ actualCount) := by
  unfold observedParts
  rw [observedHead.2]
  have stride : stepOK 128 := by unfold stepOK; decide
  refine ⟨uniqueHeight _ _ _ stride (Nat.zero_le _), ?_⟩
  intro n
  rw [coveredHeight _ _ _ _ stride (Nat.zero_le _)]
  simp

theorem byteCountFits (s : Plan) (h : Ready s) :
    byteCap - s.bytes + s.bytes = byteCap ∧ s.pending.length + 1 ≤ blockCap :=
  ⟨Nat.sub_add_cancel (Nat.le_of_lt h.2.2.2), h.2.1⟩

#print axioms observedChunks
#print axioms observedReimport
#print axioms observedUnique
#print axioms byteCountFits

end Ghost.EraArchive
