import DomainCases
import FixedAmounts

namespace Ghost.Amounts

def constant (r i : Nat) := ((fixed r i).getD 0).val

/-- At non-amount rows, supply the fixed bytes imposed at these same
    positions in other permutations. Unselected bytes may be zero. -/
def filled (x : Parts) : Trace := fun r c =>
  if r = 120 ∨ r = 984 then grid x r c
  else if 3105 ≤ c ∧ c < 3361 then
    atBit (constant r ((c-3105)/8)) ((c-3105)%8)
  else grid x r c

theorem constants (i : Fin 20) :
    fixed 120 i = some 0 ∧ fixed 984 i = some 0 := by
  revert i
  decide

theorem otherRows :
    fixed 96 9 = some 1 ∧ fixed 960 9 = some 1 ∧ fixed 48 9 = some 0 := by decide

theorem size (x : Parts) (r c : Nat) : filled x r c < modulus := by
  unfold filled
  split
  · exact fieldSize _ _ _
  split
  · exact Nat.lt_trans (bitBelow _ _) (by decide)
  · exact fieldSize _ _ _

theorem sameSelected (x : Parts) {r : Nat} (selected : r = 120 ∨ r = 984) :
    filled x r = grid x r := by
  funext c
  simp only [filled,if_pos selected]

theorem sameUpper (x : Parts) (r c : Nat) (hc : 3802 ≤ c) : filled x r c = grid x r c := by
  simp [filled,show ¬c < 3361 by omega]

theorem otherBits (x : Parts) {r i k : Nat} (other : ¬(r = 120 ∨ r = 984))
    (hi : i < 32) (hk : k < 8) :
    filled x r (3105+8*i+k) = atBit (constant r i) k := by
  rw [filled,if_neg other,if_pos (by omega),
    show (3105+8*i+k-3105)/8 = i by omega,show (3105+8*i+k-3105)%8 = k by omega]

theorem otherByte (x : Parts) {r i : Nat} (other : ¬(r = 120 ∨ r = 984)) (hi : i < 32) :
    hidden (filled x) r i = constant r i := by
  have within : constant r i < 256 := Fin.isLt _
  rw [← reconstructByte within]
  unfold hidden octet
  simp only [otherBits x other hi (by decide : 0 < 8),otherBits x other hi (by decide : 1 < 8),
    otherBits x other hi (by decide : 2 < 8),otherBits x other hi (by decide : 3 < 8),
    otherBits x other hi (by decide : 4 < 8),otherBits x other hi (by decide : 5 < 8),
    otherBits x other hi (by decide : 6 < 8),otherBits x other hi (by decide : 7 < 8)]

theorem everyBit (x : Parts) (r i k : Nat) (hi : i < 32) (hk : k < 8) :
    bit (filled x r (3105+8*i+k)) := by
  by_cases sel : r = 120 ∨ r = 984
  · rw [sameSelected x sel]
    rcases sel with rfl|rfl
    · rw [selectedRow x 120 x.sum (.inl ⟨rfl,rfl⟩) i k hi hk]
      exact fieldBit (bitBelow _ _)
    · rw [selectedRow x 984 x.rest (.inr ⟨rfl,rfl⟩) i k hi hk]
      exact fieldBit (bitBelow _ _)
  · rw [otherBits x sel hi hk]
    exact fieldBit (bitBelow _ _)

theorem literals {x : Parts} (fits : x.sum < 2^96) {r i : Nat} {v : Fin 256}
    (hi : i < 20) (pin : fixed r i = some v) : hidden (filled x) r i = v.val := by
  by_cases sel : r = 120 ∨ r = 984
  · have targets := constants ⟨i,hi⟩
    simp only at targets
    have zero : v = 0 := by
      rcases sel with rfl|rfl
      · exact Option.some.inj (pin.symm.trans targets.1)
      · exact Option.some.inj (pin.symm.trans targets.2)
    have same : hidden (filled x) r i = hidden (grid x) r i := by
      simp only [hidden,sameSelected x sel]
    rw [same,zero]
    rcases sel with rfl|rfl
    · rw [selectedByte x 120 x.sum (.inl ⟨rfl,rfl⟩) i (by omega),zeros fits hi]
      rfl
    · have e : x.rest < 2^96 := by unfold Parts.sum at fits; omega
      rw [selectedByte x 984 x.rest (.inr ⟨rfl,rfl⟩) i (by omega),zeros e hi]
      rfl
  · rw [otherByte x sel (by omega),constant,pin]
    rfl

end Ghost.Amounts

#print axioms Ghost.Amounts.constants
#print axioms Ghost.Amounts.otherRows
#print axioms Ghost.Amounts.size
#print axioms Ghost.Amounts.sameSelected
#print axioms Ghost.Amounts.sameUpper
#print axioms Ghost.Amounts.otherBits
#print axioms Ghost.Amounts.otherByte
#print axioms Ghost.Amounts.everyBit
#print axioms Ghost.Amounts.literals
