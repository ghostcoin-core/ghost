import LeafCases

namespace Ghost.Opening
namespace Samples

set_option maxHeartbeats 8000000

theorem checkedLevel (s : Sample) (tag : List Nat) (r n : Nat)
    (seen : Observed s r 89 r)
    (side : bit (s.trace r directionColumn))
    (select : ∀ j, combineChild (s.trace r directionColumn)
      (pairLE (slice s r (tag.length+1)) j) (pairLE (slice s r (tag.length+1+32)) j) =
        digestAt s.trace (r - 1) j)
    (input : asKey (tag ++ [n] ++ (vector (slice s r (tag.length+1)) ++
      vector (slice s r (tag.length+1+32)))) = fragment s r 89)
    (out : Reports s.trace (r + rounds - 1) (Sample.packed (lastBytes s r))) :
    Level exampleHash tag s.trace r n := by
  refine ⟨s.canonical _ _,side,?_,?_,?_,?_⟩
  · rw [leftChild,linkWord]
    exact sliceBound _ _ _
  · rw [rightChild,linkWord]
    exact sliceBound _ _ _
  · simp only [leftChild,rightChild,linkWord]
    exact select
  · simp only [nodeHash,leftChild,rightChild,linkWord]
    rw [observedInput seen input]
    exact out

theorem coinLevels (i : Fin 5) :
    TreeRows exampleHash coin.treeTag (payments i).trace coin.treeRow treeDepth := by
  apply Sample.finite
  intro n
  apply checkedLevel _ _ _ _ ((coinObservations i).2.2 n)
  all_goals revert i n; try unfold Reports
  all_goals try unfold bit
  all_goals decide +kernel

theorem dataLevels (b : Bool) :
    TreeRows exampleHash data.treeTag (disposition b).trace data.treeRow treeDepth := by
  apply Sample.finite
  intro n
  apply checkedLevel _ _ _ _ ((dataObservations b).2 n)
  all_goals revert b n; try unfold Reports
  all_goals try unfold bit
  all_goals decide +kernel

theorem coinMembers (i : Fin 5) : MemberRows exampleHash (pay i) := by
  refine ⟨checkedRows.1 i,coinInputs i,coinLevels i,?_⟩
  revert i
  unfold Published
  decide +kernel

theorem dataMembers (b : Bool) : MemberRows exampleHash (act b) := by
  refine ⟨checkedRows.2 b,dataInputs b,?_,?_⟩
  · cases b <;> apply dataLevels
  · revert b
    unfold Published
    decide +kernel

end Samples

end Ghost.Opening
#print axioms Ghost.Opening.Samples.checkedLevel
#print axioms Ghost.Opening.Samples.coinLevels
#print axioms Ghost.Opening.Samples.dataLevels
#print axioms Ghost.Opening.Samples.coinMembers
#print axioms Ghost.Opening.Samples.dataMembers
