import RuleSelection

namespace Ghost.Rule

open Ghost.Opening

variable {t : Trace}

theorem packedByte {f : Word} (ok : ∀ i < 8, f i = 0 ∨ f i = 1) : octet f < 256 := by
  have small (i : Nat) (h : i < 8) : f i ≤ 1 := by
    have := ok i h
    omega
  have h0 := small 0 (by decide)
  have h1 := small 1 (by decide)
  have h2 := small 2 (by decide)
  have h3 := small 3 (by decide)
  have h4 := small 4 (by decide)
  have h5 := small 5 (by decide)
  have h6 := small 6 (by decide)
  have h7 := small 7 (by decide)
  unfold octet
  omega

theorem readBound (g : Gates t) {start i : Nat}
    (ok : firstRow start i < 2048) : readBlock t start i < 256 := by
  let cells := fun b => t (firstRow start i) (blockBase + 8 * (i % blockBytes) + b)
  have bounds : ∀ k < 8, cells k = 0 ∨ cells k = 1 := by
    intro k hk
    exact binary (g.canonical _ ok _ (by unfold blockBase blockBytes; omega))
      (g.bits _ ok _ (by omega) (by unfold blockBytes; omega))
  have small := packedByte bounds
  change octet cells % modulus < 256
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) small

theorem namedBytes (g : Gates t) (row : Nat) (hr : row < 2048) :
    Bytes32 (carried t row overrideBase) := by
  intro i hi
  have ok : designated t ⟨i,hi⟩ < 256 := readBound g (visibleRows ⟨i,hi⟩).1
  rw [overridePresent g] at ok
  unfold carried
  rw [overrideBytes g hr hi]
  exact ok

theorem chosenBytes (g : Gates t) (on : switch t = 1) (row : Nat) (hr : row < 2048) :
    Bytes32 (carried t row ruleBase) := by
  intro i hi
  have ok : effective t ⟨i,hi⟩ < 256 := readBound g (visibleRows ⟨i,hi⟩).2
  rw [rulePresent g on] at ok
  unfold carried
  rw [ruleBytes g hr hi]
  exact ok

end Ghost.Rule

#print axioms Ghost.Rule.packedByte
#print axioms Ghost.Rule.readBound
#print axioms Ghost.Rule.namedBytes
#print axioms Ghost.Rule.chosenBytes
