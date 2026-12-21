import PackedRows

namespace Ghost.Opening
namespace Samples

set_option maxHeartbeats 4000000

theorem leafRecord (s : Sample) (p : Plan) (r next : Nat) (isCoin : Bool)
    (seen : LeafSeen s r)
    (adjacent : next = r + 2*rounds)
    (fp : asKey (p.fingerprintTag ++ List.ofFn (fun i : Fin 178 => atOffset s r (p.fingerprintStart + i.val))) = fragment s r 204)
    (first : Reports s.trace (next - 1) (Sample.packed (lastBytes s (r + rounds))))
    (link : ∀ j, pairLE (slice s next (priorOffset isCoin)) j % modulus =
      digestAt s.trace (next - 1) j)
    (input : asKey (commitMessage p isCoin
      (vector (slice s next (priorOffset isCoin))) (vector (slice s next 59))) =
        fragment s next 91)
    (last : Reports s.trace (next + rounds - 1) (Sample.packed (lastBytes s next))) :
    LeafRows exampleHash p s.trace r next isCoin := by
  subst next
  constructor
  · rfl
  · rw [fpHash,bodyWord,observedInput seen.1 fp]
    exact first
  · rw [linkWord]
    exact sliceBound _ _ _
  · rw [linkWord]
    exact link
  · simp only [linkWord]
    rw [observedInput seen.2 input]
    exact last

theorem coinInputs (i : Fin 5) : InputRows exampleHash (pay i) := by
  change LeafRows _ coin (payments i).trace coin.fingerprintRow coin.commitmentRow true
  apply leafRecord _ _ _ _ _ (coinObservations i).1
  all_goals revert i; try unfold Reports
  all_goals decide +kernel

theorem dataInputs (b : Bool) : InputRows exampleHash (act b) := by
  suffices input : LeafRows exampleHash data (disposition b).trace data.fingerprintRow
      data.commitmentRow false by cases b <;> exact input
  apply leafRecord _ _ _ _ _ (dataObservations b).1
  all_goals revert b; try unfold Reports
  all_goals decide +kernel

theorem coinOutputs (i : Fin 5) : OutputRows exampleHash (pay i) := by
  refine ⟨checkedRows.1 i,rfl,?_,?_⟩
  · apply leafRecord _ _ _ _ _ (coinObservations i).2.1
    all_goals revert i; try unfold Reports
    all_goals decide +kernel
  · revert i
    unfold Published
    decide +kernel

end Samples

end Ghost.Opening
#print axioms Ghost.Opening.Samples.leafRecord
#print axioms Ghost.Opening.Samples.coinInputs
#print axioms Ghost.Opening.Samples.dataInputs
#print axioms Ghost.Opening.Samples.coinOutputs
