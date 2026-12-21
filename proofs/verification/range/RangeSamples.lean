import RangeCost

namespace Ghost.Range

-- Kernel arithmetic examples. The constant result is used only to run
-- the work and layout checks. These examples make no binding claim.
def demoHash : Hash := fun _ => 0
def piece (work : Nat) : Node := ⟨0,work⟩
def thirteen : Path := ⟨13,[piece 11,piece 19],[piece 36,piece 13]⟩
def finalSlot : Path := ⟨13,[],[piece 36,piece 42]⟩
def badWork : Path := ⟨2,[piece (capacity-1)],[]⟩
def items := (List.range 13).map (fun i => piece (i+1))

def agrees (row : Nat × Nat × Nat × Nat × List Nat × List Nat) :=
  let (i,w,prior,total,sibs,others) := row
  let p : Path := ⟨13,sibs.map piece,others.map piece⟩
  decide (items[i]? = some (piece w) ∧
    expected items i = (⟨prior,total⟩ : Position) ∧
    verify demoHash 0 i (piece w) p = some (Position.mk prior total))

theorem allPositions : observations.map Prod.fst = List.range 13 ∧
    observations.all agrees = true := by decide +kernel

theorem threePeaks : peaks 13 = [3,2,0] := by decide +kernel

theorem middleWork :
    verify demoHash 0 11 (piece 12) thirteen = some ⟨66,91⟩ := by decide +kernel

theorem lastWork :
    verify demoHash 0 12 (piece 13) finalSlot = some ⟨78,91⟩ := by decide +kernel

theorem wrongCount :
    verify demoHash 0 13 (piece 13) finalSlot = none := by decide +kernel

theorem extraSibling :
    verify demoHash 0 12 (piece 13) thirteen = none := by decide +kernel

theorem wrongRoot :
    verify demoHash 1 11 (piece 12) thirteen = none := by decide +kernel

theorem addingOne :
    verify demoHash 0 0 (piece 1) badWork = none := by decide +kernel

theorem maxWork :
    verify demoHash 0 0 (piece 0) badWork = some ⟨0,capacity-1⟩ := by decide +kernel

theorem stackExample :
    tips (build demoHash items) = [piece 36,piece 42,piece 13] := by decide +kernel

theorem allThirteen : fromLeaves demoHash items = some 0 := by decide +kernel

theorem wouldOverflow :
    fromLeaves demoHash [piece 1,piece (capacity-1)] = none := by decide +kernel

theorem wouldOverflowBag :
    fromLeaves demoHash [piece 1,piece 1,piece (capacity-2)] = none := by decide +kernel

end Ghost.Range

#print axioms Ghost.Range.allPositions
#print axioms Ghost.Range.threePeaks
#print axioms Ghost.Range.middleWork
#print axioms Ghost.Range.lastWork
#print axioms Ghost.Range.wrongCount
#print axioms Ghost.Range.extraSibling
#print axioms Ghost.Range.wrongRoot
#print axioms Ghost.Range.addingOne
#print axioms Ghost.Range.maxWork
#print axioms Ghost.Range.stackExample
#print axioms Ghost.Range.allThirteen
#print axioms Ghost.Range.wouldOverflow
#print axioms Ghost.Range.wouldOverflowBag
