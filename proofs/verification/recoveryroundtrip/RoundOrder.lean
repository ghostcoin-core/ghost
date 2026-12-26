import RoundRun

namespace Ghost.RecoveryRoundtrip

open StateCopy

theorem changedOnce (p : Point) (x : Batch) : (changed p x).Nodup :=
  List.Pairwise.filter _ (uniqueOnce _)

theorem swapRows (s : Nested) (a i j : Nat) (v w : Option Stored) (diff : i ≠ j) :
    putNested (putNested s a i v) a j w = putNested (putNested s a j w) a i v := by
  funext owner
  by_cases same : owner = a
  · subst owner
    simp only [putNested,write,↓reduceIte,Option.getD_some,Option.some.injEq]
    funext k
    by_cases eq : k = i
    · simp [write,eq,diff]
    · simp [write,eq]
  · simp [putNested,write,same]

theorem swapEmits (b : Base) (v : Nat → Stored) (fs : Fields) (i j : Nat) :
    emit b v (emit b v fs i) j = emit b v (emit b v fs j) i := by
  by_cases eq : i = j
  · subst j; rfl
  · simp only [emit,update,first,current,staged,id_eq,nestedRead]
    simp only [eq,Ne.symm eq,and_false,↓reduceIte]
    rw [swapRows _ _ i j _ _ eq,swapRows _ _ i j _ _ eq]

theorem emitOrder (b : Base) (v : Nat → Stored) (fs : Fields)
    {is js : List Nat} (perm : is.Perm js) :
    is.foldl (emit b v) fs = js.foldl (emit b v) fs := by
  induction perm generalizing fs with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap i j tail => simp only [List.foldl_cons,swapEmits b v fs i j]
  | trans _ _ ih1 ih2 => exact (ih1 _).trans (ih2 _)

-- An arbitrary Go iteration of the changed slot map yields the very
-- same four maps as the representative order in the synthetic trace.
theorem phaseOrder (b : Base) (p : Point) (x : Batch) (order : List Nat)
    (perm : order.Perm (changed p x)) :
    update id b.values (order.foldl (emit b (output b p x)) p.fields)
      (.account b.owner) (some x.slim) = (phase b p x).fields := by
  rw [emitOrder _ _ _ perm]
  rfl

end Ghost.RecoveryRoundtrip

#print axioms Ghost.RecoveryRoundtrip.changedOnce
#print axioms Ghost.RecoveryRoundtrip.swapRows
#print axioms Ghost.RecoveryRoundtrip.swapEmits
#print axioms Ghost.RecoveryRoundtrip.emitOrder
#print axioms Ghost.RecoveryRoundtrip.phaseOrder
