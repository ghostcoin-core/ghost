import PublicWindow

namespace Ghost.Witness

def lastEpoch (pin : Nat) := ((pin-1) / epoch) * epoch

def keys (pin : Nat) :=
  let last := lastEpoch pin
  0 :: [last-epoch,last].filter (fun k => 0 < k)

def seed (height : Nat) :=
  if height ≤ epoch + lag then 0 else (height-lag-1) / epoch * epoch

theorem keyCount (pin : Nat) : 1 ≤ (keys pin).length ∧ (keys pin).length ≤ 3 := by
  have bound (a b : Nat) : 1 ≤ (0 :: [a,b].filter (fun n => 0 < n)).length ∧
      (0 :: [a,b].filter (fun n => 0 < n)).length ≤ 3 := by
    simp only [List.filter_cons,List.filter_nil]
    split <;> split <;> simp
  exact bound _ _

theorem included {pin k : Nat} : k ∈ keys pin ↔
    k = 0 ∨ k = lastEpoch pin - epoch ∨ k = lastEpoch pin := by
  simp [keys]
  omega

theorem keyOrder (pin : Nat) : (keys pin).Pairwise (· < ·) := by
  simp only [keys,List.filter_cons,List.filter_nil,decide_eq_true_eq]
  unfold epoch
  split <;> split <;> simp <;> omega

theorem savedBelow {pin k : Nat} (start : 0 < pin) (saved : k ∈ keys pin) :
    k < pin ∧ k % epoch = 0 := by
  rw [included] at saved
  unfold lastEpoch epoch at *
  omega

theorem epochFormula (height : Nat) : seed height = (height-257) / 8192 * 8192 := by
  unfold seed epoch lag
  split <;> omega

theorem allKeys {pin height : Nat} (newer : pin < height) (older : seed height < pin) :
    seed height ∈ keys pin := by
  rw [included]
  rw [epochFormula] at *
  unfold lastEpoch epoch
  omega

theorem keySource {pin height : Nat} (newer : pin < height) :
    (seed height < pin ∧ seed height ∈ keys pin) ∨
    (pin ≤ seed height ∧ seed height < height) := by
  by_cases old : seed height < pin
  · exact Or.inl ⟨old,allKeys newer old⟩
  · right
    rw [epochFormula] at *
    omega

theorem knownDistance {pin height : Nat} (newer : pin < height)
    (near : height ≤ pin + window) :
    seed height ∈ keys pin ∨ pin ≤ seed height ∧ seed height - pin < 1024 := by
  rcases keySource newer with h | h
  · exact .inl h.2
  · unfold window at near
    exact .inr (by omega)

theorem noEpochSearch {pin height : Nat} (newer : pin < height) :
    (keys pin).length ≤ 3 ∧ (seed height < pin → seed height ∈ keys pin) :=
  ⟨(keyCount _).2,allKeys newer⟩

theorem webKeys : keyCases.length = 12 ∧
    keyCases.all (fun row => decide (row.2 = keys row.1)) = true := by decide +kernel

end Ghost.Witness

#print axioms Ghost.Witness.keyCount
#print axioms Ghost.Witness.included
#print axioms Ghost.Witness.keyOrder
#print axioms Ghost.Witness.savedBelow
#print axioms Ghost.Witness.epochFormula
#print axioms Ghost.Witness.allKeys
#print axioms Ghost.Witness.keySource
#print axioms Ghost.Witness.knownDistance
#print axioms Ghost.Witness.noEpochSearch
#print axioms Ghost.Witness.webKeys
