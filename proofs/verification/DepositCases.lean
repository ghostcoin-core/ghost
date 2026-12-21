import Observed

namespace Ghost.Opening
namespace Samples

set_option maxHeartbeats 4000000

def signed (i : Fin 3) :=
  match i.val with
  | 0 => coinOrigin
  | 1 => dataPrior
  | _ => dataOrigin

def decoded (i : Fin 3) :=
  (signed i).decode (if i.val = 0 then .coinV2 else .dataV2)

theorem parsedExamples : ∀ i, (signed i).request (decoded i) := by
  intro i
  refine ⟨?_,rfl,?_,⟨0,?_⟩,⟨⟨0,by decide⟩,?_⟩,?_⟩
  · revert i; decide +kernel
  · revert i; decide +kernel
  · revert i; decide +kernel
  · revert i; decide +kernel
  · have cases : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases cases with rfl | rfl | rfl
    · change 0 < (decoded 0).value ∧ (decoded 0).value < 2^96
      decide +kernel
    · change (decoded 1).value = nodeReserve
      decide +kernel
    · change (decoded 2).value = nodeReserve
      decide +kernel

theorem reportedExamples (i : Fin 3) : (signed i).report exampleHash (decoded i) := by
  have event : exampleHash (decoded i).tag = Sample.packed (signed i).topic := by
    apply congrArg Sample.packed
    revert i
    decide +kernel
  have leaf : (decoded i).leaf exampleHash = (signed i).recorded := by
    clear event
    rw [Deposit.leaf,depositMessage]
    have atWord : ∀ i, (observations.lookup (asKey (depositFields (decoded i).kind
        (decoded i).fp (decoded i).value))).getD 0 = ((signed i).logData >>> 64) % 256^32 := by
      decide +kernel
    unfold exampleHash
    rw [atWord]
    funext j
    revert i j
    decide +kernel
  refine ⟨?_,?_,event,leaf,?_⟩
  · clear event leaf
    revert i
    unfold Location.valid
    decide +kernel
  · clear event leaf
    revert i
    decide +kernel
  · rw [Deposit.logData,leaf]
    clear event leaf
    revert i
    decide +kernel

theorem originPlaces :
    coinOrigin.loc = ⟨0,0⟩ ∧ dataPrior.loc = ⟨0,0⟩ ∧ dataOrigin.loc = ⟨0,1⟩ ∧
    Sample.packed coinOrigin.root = (pay 1).packet.digest nodeRoot ∧
    Sample.packed dataPrior.root = Sample.packed dataOrigin.root ∧
    ∀ b, Sample.packed dataOrigin.root = (act b).packet.digest nodeRoot := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
  · funext j; revert j; decide +kernel
  · rfl
  · intro b; funext j; revert b j; decide +kernel

end Samples

end Ghost.Opening
#print axioms Ghost.Opening.Samples.parsedExamples
#print axioms Ghost.Opening.Samples.reportedExamples
#print axioms Ghost.Opening.Samples.originPlaces
