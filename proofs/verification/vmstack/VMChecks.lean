import VMTrials
import VMObserved

namespace Ghost.VMStack

theorem trialCounts : observed.length = 256 ∧ shuffled.length = 32 ∧
    pushed.length = 132 ∧ bitmaps.length = 16 ∧ jumps.length = 7 := by decide

theorem boundaries : table.map predict = observed := by decide

theorem allRearrangements : table.flatMap testShuffle = shuffled := by decide

theorem allImmediates : table.flatMap testPush = pushed := by decide

theorem storedBytes : bitmaps.all testBitmap = true := by decide

theorem actualJumps : jumps.all testJump = true := by decide

theorem coverage : (observed.filter (fun r => r.low > 0)).length = 92 ∧
    (observed.filter (fun r => r.high < limit)).length = 68 ∧
    (observed.filter (fun r => r.frozen || r.constructor)).length = 25 ∧
    (observed.filter (fun r => r.external)).length = 3 := by decide

end Ghost.VMStack

#print axioms Ghost.VMStack.trialCounts
#print axioms Ghost.VMStack.boundaries
#print axioms Ghost.VMStack.allRearrangements
#print axioms Ghost.VMStack.allImmediates
#print axioms Ghost.VMStack.storedBytes
#print axioms Ghost.VMStack.actualJumps
#print axioms Ghost.VMStack.coverage
