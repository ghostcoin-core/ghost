import RoundChecks

namespace Ghost.RecoveryRoundtrip

open PathRecovery

def fitsWords (xs : StateFinal.Writes) := xs.all (fun w => decide (w.2 < 256^32))
def fitsKeys (xs : StateFinal.Writes) :=
  (xs.map Prod.fst).all (fun k => decide (0 < k ∧ k < 256^32))

theorem allWords {xs : StateFinal.Writes} (ok : fitsWords xs) :
    ∀ w ∈ xs, bound 32 w.2 := by
  unfold bound
  exact fun w mem => of_decide_eq_true (List.all_eq_true.mp ok w mem)

theorem observedNumeric :
    Numeric observed.base (observed.x.writes ++ observed.y.writes) := by
  refine ⟨rfl,?_,allWords (by decide)⟩
  exact patchBound StateFinal.zeroes observed.initial
    (fun _ => by exact (by decide : 0 < 256^32)) (allWords (by decide))

theorem observedFits : Fits observed.base (observed.x.writes ++ observed.y.writes) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold bound; decide
  · unfold bound; decide
  · unfold bound; decide
  · have labels : fitsKeys (observed.x.writes ++ observed.y.writes) := by decide
    unfold bound
    exact fun k hit => of_decide_eq_true (List.all_eq_true.mp labels k hit)

theorem observedParent : valid observed.ops (parent observed.store.bg observed.base) := by
  intro addr a hit
  by_cases owner : addr = observed.base.owner
  · subst addr
    simp only [parent,render,put,↓reduceIte,Option.some.injEq] at hit
    subst a
    decide
  · simp [parent,render,put,owner,Trial.store] at hit

theorem observedBacking : Backing observed.store observed.base observed.last := by
  refine ⟨observedParent,?_,?_,?_,?_,sameIteration,?_,?_⟩
  · unfold bound; decide
  · unfold bound; decide
  · unfold bound; decide
  · decide
  · decide
  · decide

-- The four observed slots are also a concrete instance of the
-- all-keys theorem, with its input and retention premises discharged.
theorem observedEveryKey (k : Nat) :
    (readSlot (post observed.store.bg observed.base observed.last) observed.owner k).map number =
      some (StateFinal.patch observed.base.disk (observed.x.writes ++ observed.y.writes) k) ∧
    (afterRead observed.store observed.base observed.last k).map number =
      some (observed.base.disk k) :=
  numericTrip observedNumeric
    (copiedPair observed.base observed.x observed.y (numericWords observedNumeric))
    observedFits observedBacking k

end Ghost.RecoveryRoundtrip

#print axioms Ghost.RecoveryRoundtrip.allWords
#print axioms Ghost.RecoveryRoundtrip.observedNumeric
#print axioms Ghost.RecoveryRoundtrip.observedFits
#print axioms Ghost.RecoveryRoundtrip.observedParent
#print axioms Ghost.RecoveryRoundtrip.observedBacking
#print axioms Ghost.RecoveryRoundtrip.observedEveryKey
