import RuleCells

namespace Ghost.Rule

open Ghost.Opening

variable {t : Trace} {i r c : Nat}

theorem binary {x : Nat} (lt : x < modulus) (eq : bit x) : x = 0 ∨ x = 1 := by
  have z := zeroProduct eq
  unfold modulus at *
  omega

theorem mode (g : Gates t) : switch t = 0 ∨ switch t = 1 :=
  binary (g.canonical 0 (by decide) useBit (by decide)) g.boolean

theorem preserved (g : Gates t) (row : r < 2048) (lo : useBit ≤ c) (hi : c < 3890) :
    t r c = t 0 c := by
  induction r with
  | zero => rfl
  | succ r ih => exact (g.stable r (by omega) _ lo hi).trans (ih (by omega))

theorem carriedBit (g : Gates t) (row : r < 2048) : t r useBit = switch t :=
  preserved g row (by decide) (by decide)

theorem ruleBytes (g : Gates t) (row : r < 2048) (small : i < 32) :
    t r (ruleBase+i) = t 0 (ruleBase+i) :=
  preserved g row (by unfold ruleBase useBit; omega) (by unfold ruleBase; omega)

theorem overrideBytes (g : Gates t) (row : r < 2048) (small : i < 32) :
    t r (overrideBase+i) = t 0 (overrideBase+i) :=
  preserved g row (by unfold overrideBase useBit; omega) (by unfold overrideBase; omega)

theorem overridePresent (g : Gates t) (i : Fin 32) :
    designated t i = t 0 (overrideBase + i.val) := by
  rw [g.named i, overrideBytes g (visibleRows i).1 i.isLt]
  exact Nat.mod_eq_of_lt (g.canonical 0 (by decide) _ (by unfold overrideBase; omega))

theorem effectiveInput (g : Gates t) (i : Fin 32) :
    effective t i = switch t * t 0 (ruleBase+i.val) % modulus := by
  rw [g.selected i, carriedBit g (visibleRows i).2, ruleBytes g (visibleRows i).2 i.isLt]

theorem plain (g : Gates t) (off : switch t = 0) : effective t = fun _ => 0 := by
  funext i
  rw [effectiveInput g i, off]
  simp

theorem rulePresent (g : Gates t) (on : switch t = 1) (i : Fin 32) :
    effective t i = t 0 (ruleBase+i.val) := by
  rw [effectiveInput g i,on,Nat.one_mul]
  exact Nat.mod_eq_of_lt (g.canonical _ (by decide) _ (by unfold ruleBase; omega))

end Ghost.Rule

#print axioms Ghost.Rule.binary
#print axioms Ghost.Rule.mode
#print axioms Ghost.Rule.preserved
#print axioms Ghost.Rule.carriedBit
#print axioms Ghost.Rule.ruleBytes
#print axioms Ghost.Rule.overrideBytes
#print axioms Ghost.Rule.overridePresent
#print axioms Ghost.Rule.effectiveInput
#print axioms Ghost.Rule.plain
#print axioms Ghost.Rule.rulePresent
