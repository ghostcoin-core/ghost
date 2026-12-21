import MappedWords

namespace Ghost.Variants

variable {l : Layout} {p : Word} {t : Trace}

def Aligned (l : Layout) : Prop :=
  ∀ {p t}, Projected l p t → Equations (view l p) (grid l t 0)

theorem ordinaryAligned : Aligned ordinary := by
  intro p t h
  have rows : Equations p (t 0) := h.rows
  exact ⟨rows.limb0, rows.limb1, rows.limb2, rows.limb3, rows.limb4, rows.limb5⟩

theorem legacyAligned : Aligned legacy := by
  intro p t h
  have rows : Equations p (t 0) := h.rows
  exact ⟨rows.limb0, rows.limb1, rows.limb2, rows.limb3, rows.limb4, rows.limb5⟩

theorem policyAligned : Aligned policy := by
  intro p t h
  have rows : PolicyRows p (t 0) := h.rows
  exact ⟨rows.limb0, rows.limb1, rows.limb2, rows.limb3, rows.limb4, rows.limb5⟩

theorem scaleAligned : Aligned scale := ordinaryAligned

theorem normalize (good : Placed l) (aligned : Aligned l) (h : Projected l p t) :
    Satisfies (view l p) (grid l t) := by
  refine ⟨byteBound h good, canonical h good, movePrivate (by decide) h.input,
    movePrivate (by decide) h.rest, constant h good, ?_, ?_, ?_, ?_, aligned h⟩
  · intro i hi
    rw [outByte l p (by omega)]
    exact h.outHigh i hi
  · intro i hi
    rw [feeByte p good (by omega)]
    exact h.feeHigh i hi
  · intro i hi
    unfold grid
    rw [if_pos (by omega)]
    exact h.carryBits i hi
  · intro i hi
    unfold grid
    rw [if_pos (by omega), if_pos (by omega)]
    exact h.exclusive i hi

end Ghost.Variants

#print axioms Ghost.Variants.ordinaryAligned
#print axioms Ghost.Variants.legacyAligned
#print axioms Ghost.Variants.policyAligned
#print axioms Ghost.Variants.scaleAligned
#print axioms Ghost.Variants.normalize
