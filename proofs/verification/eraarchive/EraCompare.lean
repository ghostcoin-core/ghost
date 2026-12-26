import EraLayout
import EraMeasured

namespace Ghost.EraArchive

-- Only the byte estimate varies in the small boundary observations.
def sampleEntry (size : Nat) : Entry :=
  ⟨(⟨⟨1, 1⟩, 0, 1, [], {}, true⟩, []), size⟩

def observe (sizes : List Nat) :=
  let s := sizes.foldl (fun plan n => put plan (sampleEntry n)) {}
  (sizes, s.emitted.flatten.length, s.emitted.length, s.bytes, s.pending.length)

theorem observedBoundaries : samples.map (fun row => observe row.1) = samples := by decide

theorem observedCount :
    actualWeightMax ≤ 65535 ∧ actualDirect = (actualCount + blockCap - 1) / blockCap := by decide

theorem observedHead :
    actualFileHead = actualCount ∧ lastHeight 0 actualFileHead maxHeight = actualCount := by decide

theorem observedFreezer : actualFrozen = actualCount + 1 ∧ actualCount ≤ cutoff := by decide

theorem observedRecords : actualRestored = true ∧ actualReexported = true := by decide

theorem observedSyncStop :
    actualStopSyncs = 2 ∧ actualStopHead = actualStopSyncs * blockCap ∧
    actualStopSnap + blockCap = actualStopHead := by decide

theorem acceptedStride : stepOK 8192 ∧ ¬ stepOK 8193 := by
  unfold stepOK
  decide

theorem exactLimit :
    (put { pending := List.replicate 127 (sampleEntry 0) } (sampleEntry 0)).pending = [] := by decide

theorem terminalOffset : emitOffset 256 257 128 1 ∧ ¬ emitOffset 0 257 128 128 := by
  unfold emitOffset
  decide

theorem lastStep : ¬ finish 128 256 128 ∧ finish 256 256 128 := by decide

#print axioms observedBoundaries
#print axioms observedCount
#print axioms observedHead
#print axioms observedFreezer
#print axioms observedRecords
#print axioms observedSyncStop
#print axioms acceptedStride
#print axioms exactLimit
#print axioms terminalOffset
#print axioms lastStep

end Ghost.EraArchive
