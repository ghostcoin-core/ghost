import HistoryFrameRows
import HistoryBytes

namespace Ghost.HistoryFrame

theorem frameCoverage : frames.length = 16 ∧ checks.length = 16 ∧
    frames.map (fun x => x.1.length) = [8,21,60,8,21,60,8,21,60,0,7,9,20,22,33,35] ∧
    checks.map (fun x => x.2.2.reads.length) = [1,1,1,1,1,2,3,3,3,3,3,3,3,3,3,3] := by
  decide +kernel

theorem frameDifferential : frames.map (fun x => decodeBlock x.1) = frames.map Prod.snd := by
  decide +kernel

theorem slotsDifferential :
    checks.map (fun x => coveredSlots x.2.1 x.1) = checks.map (fun x => x.2.2) := by
  decide +kernel

theorem gateDifferential :
    checks.map (fun x => covers x.2.1 x.1) =
      checks.map (fun x => x.2.2.map (fun _ => ())) := by
  decide +kernel

#print axioms frameCoverage
#print axioms frameDifferential
#print axioms slotsDifferential
#print axioms gateDifferential

end Ghost.HistoryFrame
