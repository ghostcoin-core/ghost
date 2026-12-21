import FrontFunding
import DepositCases

namespace Ghost.Opening.Frontier
open Samples

-- These are the signed deposit records extracted by the test runner.
-- No hypothesis about hash outputs is needed to show that the leaf
-- append relation can process the observed positions and nonzero words.
def observedRow (d : DepositBytes) : Row := ⟨d.loc, d.recorded⟩

theorem coinAppend (K : Hash) :
    ∃ u a, Runs K nodeCoinTree firstTree (emptyTape K nodeCoinTree)
      [observedRow coinOrigin] u a := by
  unfold observedRow
  rw [originPlaces.1]
  refine ⟨_,_,.more (height := 1) (v := coinOrigin.recorded) ?_ (.done ..)⟩
  exact ⟨by decide,by decide,⟨0,by decide +kernel⟩⟩

theorem dataAppends (K : Hash) :
    ∃ u a, Runs K nodeDataTree firstTree (emptyTape K nodeDataTree)
      [observedRow dataPrior, observedRow dataOrigin] u a := by
  unfold observedRow
  rw [originPlaces.2.1,originPlaces.2.2.1]
  refine ⟨_,_,.more (height := 1) (v := dataPrior.recorded) ?_
    (.more (height := 1) (v := dataOrigin.recorded) ?_ (.done ..))⟩
  · exact ⟨by decide,by decide,⟨0,by decide +kernel⟩⟩
  · refine ⟨?_,?_,⟨0,by decide +kernel⟩⟩
    · change 1 ≤ capacity
      decide
    · change Tree.space ⟨0,1,0,blank⟩ 1 = true
      decide

end Ghost.Opening.Frontier

#print axioms Ghost.Opening.Frontier.coinAppend
#print axioms Ghost.Opening.Frontier.dataAppends
