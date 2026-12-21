import HintPacking

namespace Ghost.Hint

variable {r s t w h : Row}

theorem combined (ok : RowMatches r w h) :
    word r = expected w h 8 ∧ bitCount r 8 = total h 8 ∧
    0 ≤ bitCount r 8 ∧ bitCount r 8 ≤ 8 ∧ ∀ i < 3, 0 ≤ limb r i ∧ limb r i < 65536 := by
  have bound := howMany ok (Nat.le_refl 8)
  exact ⟨allResults ok,bound.1,by omega,by omega,fun _ lt => limbFits ok lt⟩

theorem uniquelyPacked (a : RowMatches r w h) (b : RowMatches s w h) :
    (∀ i < 3, limb r i = limb s i) ∧ bitCount r 8 = bitCount s 8 := by
  have eq := (allResults a).trans (allResults b).symm
  have ar := limbFits a (by decide : 0 < 3)
  have br := limbFits a (by decide : 1 < 3)
  have cr := limbFits a (by decide : 2 < 3)
  have as' := limbFits b (by decide : 0 < 3)
  have bs := limbFits b (by decide : 1 < 3)
  have cs := limbFits b (by decide : 2 < 3)
  unfold word at eq
  refine ⟨?_,(combined a).2.1.trans (combined b).2.1.symm⟩
  intro i lt
  have positions : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases positions with e|e|e <;> subst i <;> omega

theorem extractedLimbs (ok : RowMatches r w h) :
    limb r 0 = expected w h 8 % 65536 ∧
    limb r 1 = expected w h 8 / 65536 % 65536 ∧
    limb r 2 = expected w h 8 / 4294967296 := by
  have lo := limbFits ok (by decide : 0 < 3)
  have mid := limbFits ok (by decide : 1 < 3)
  have hi := limbFits ok (by decide : 2 < 3)
  rw [← allResults ok]
  unfold word
  omega

theorem noHints (ok : RowMatches r w h) (empty : bitCount r 8 = 0) :
    ∀ i < 8, h i = 0 := by
  have vanish : ∀ k, k ≤ 8 → bitCount r k = 0 → ∀ i < k, h i = 0 := by
    intro k
    induction k with
    | zero => intros; omega
    | succ k ih =>
      intro le none i lt
      have b := chosenBit ok le
      unfold isBit at b
      have rest := howMany ok (by omega : k ≤ 8)
      have value : r (82*k+68) = h k := ok.chosen k le
      rw [bitCount,value] at none
      by_cases last : i = k
      · subst i; omega
      · exact ih (by omega) (by omega) i (by omega)
  exact vanish 8 (Nat.le_refl _) empty

theorem clearHints (ok : RowMatches r w h) (empty : bitCount r 8 = 0) :
    ∀ k < 8, packed (lane r k) 70 6 = (decompose (w k)).1 := by
  intro k size
  rw [← resultAt,oneLane ok size,noHints ok empty k size]
  simp [useHint]

end Ghost.Hint

#print axioms Ghost.Hint.combined
#print axioms Ghost.Hint.uniquelyPacked
#print axioms Ghost.Hint.extractedLimbs
#print axioms Ghost.Hint.noHints
#print axioms Ghost.Hint.clearHints
