import Fees

namespace Ghost.Bundle

/-- Exact lookup when the header references exist. A failed quote of the
current window aborts before any previous match. -/
def choose (atHeight : Nat → Nat) (h gas paid : Nat) (u : Nat) : Prop :=
  let current := windowStart h
  let last := windowStart (current - 1)
  quoted (atHeight current) gas ∧
    if charge (atHeight current) gas = paid then u = current
    else current ≠ 0 ∧ quoted (atHeight last) gas ∧
      charge (atHeight last) gas = paid ∧ u = last

variable {refs : Nat → Nat} {h gas paid u v beta : Nat}

theorem exactMatch (ok : choose refs h gas paid u) :
    quoted (refs u) gas ∧ charge (refs u) gas = paid := by
  unfold choose at ok
  dsimp at ok
  rcases ok with ⟨cur, hit⟩
  split at hit
  · subst u
    exact ⟨cur, by assumption⟩
  · rcases hit with ⟨_, a, b, rfl⟩
    exact ⟨a, b⟩

theorem singleChoice (a : choose refs h gas paid u) (b : choose refs h gas paid v) :
    u = v := by
  unfold choose at a b
  dsimp at a b
  split at a <;> split at b <;> grind

theorem noLongWalk (ok : choose refs h gas paid u) :
    u ≤ h ∧ h - u ≤ 7 ∧ u % 4 = 0 := by
  have := windowRange h
  unfold choose at ok
  dsimp at ok
  rcases ok with ⟨_, hit⟩
  split at hit
  · omega
  · have := lastWindow hit.1
    have := windowRange (windowStart h - 1)
    omega

theorem matchedSplit (ok : choose refs h gas paid u) (valid : covered (refs u) gas beta) :
    paid = burn (refs u) gas beta + tip (refs u) gas beta ∧
    gas * beta ≤ burn (refs u) gas beta ∧ paid < modulus := by
  rw [← (exactMatch ok).2]
  exact ⟨(exactSplit valid).1.symm, burnCovers .., valid.1.2.2.2.2.2⟩

end Ghost.Bundle

#print axioms Ghost.Bundle.exactMatch
#print axioms Ghost.Bundle.singleChoice
#print axioms Ghost.Bundle.noLongWalk
#print axioms Ghost.Bundle.matchedSplit
