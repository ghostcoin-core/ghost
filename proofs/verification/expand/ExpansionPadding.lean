import MatrixBinding

namespace Ghost.Expand
open Ghost.Hint

def blank : Row := fun _ => 0

theorem paddingField (i : Nat) : inField (padding i) := by
  unfold inField padding padAux modulus
  repeat' first | omega | split

theorem padHead {j i : Nat} (inside : j < 8) (size : i < 24) :
    (readAt padding j).data i = 0 := by
  change padding (24*j+i) = 0
  unfold padding
  rw [if_neg (by omega),if_neg (by omega)]

theorem padBody {j i : Nat} (inside : j < 8) (size : i < 15) :
    padding (192+15*j+i) = if i = 13 then padAux else if i = 14 then 1 else 0 := by
  unfold padding
  rw [if_neg (by omega),if_pos (by omega),show (192+15*j+i-192)%15 = i by omega]

theorem padProduct {j i : Nat} (inside : j < 8) (size : i < 9) :
    top (readAt padding j) i = 0 := by
  change padding (192+15*j+i) = 0
  rw [padBody inside (by omega : i < 15),if_neg (by omega),if_neg (by omega)]

theorem padLow {j : Nat} (inside : j < 8) : low (readAt padding j) = 0 := by
  have same : packed (readAt padding j).data 0 13 = packed blank 0 13 :=
    localPack (fun _ lt => padHead inside (by omega))
  exact same.trans (by decide)

theorem padAuxiliaries {j : Nat} (inside : j < 8) :
    let d := readAt padding j
    d.nz = 0 ∧ d.inv = 0 ∧ d.act = 0 ∧ d.endBit = 0 ∧ d.aux = padAux ∧ d.after = 1 := by
  simp only [readAt]
  exact ⟨padBody inside (by decide : 9 < 15),padBody inside (by decide : 10 < 15),
    padBody inside (by decide : 11 < 15),padBody inside (by decide : 12 < 15),
    padBody inside (by decide : 13 < 15),padBody inside (by decide : 14 < 15)⟩

theorem padProgress {j : Nat} (size : j ≤ 8) :
    index padding j = 0 ∧ flag padding j = 1 := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    have prev := ih (by omega)
    have aux := padAuxiliaries size
    rw [index,prev.1,aux.2.2.1,flag]
    exact ⟨rfl,aux.2.2.2.2.2⟩

theorem validPadStep (j : Nat) (inside : j < 8) :
    Constraints (readAt padding j) (index padding j) (flag padding j) := by
  have progress := padProgress (Nat.le_of_lt inside)
  rw [progress.1,progress.2]
  obtain ⟨nz,inv,act,last,aux,after⟩ := padAuxiliaries inside
  constructor
  · intro i lt; rw [padHead inside lt]; unfold bitTest; decide
  · rw [padProduct inside (by decide),padHead inside (by decide),padHead inside (by decide)]
    decide
  · intro i lt
    rw [padProduct inside (by omega),padProduct inside (by omega),padHead inside (by omega)]
    decide
  · rw [nz]; unfold bitTest; decide
  · rw [after]; unfold bitTest; decide
  · rw [padLow inside,nz]; decide
  · rw [nz,padLow inside,inv]; decide
  · rw [act,padProduct inside (by decide),nz]; decide
  · rw [last]; decide
  · rw [last,aux]; decide
  · rw [after,act,last]; decide

theorem generatedPad : ValidRow padding blank := by
  refine ⟨fun i _ => paddingField i,?_,?_,?_,?_,?_⟩
  · unfold bitTest; decide
  · decide
  · decide
  · exact validPadStep
  · decide

theorem emptyPadding : noMessages padding blank :=
  padded generatedPad (fun _ _ => rfl) rfl

end Ghost.Expand

#print axioms Ghost.Expand.paddingField
#print axioms Ghost.Expand.padHead
#print axioms Ghost.Expand.padBody
#print axioms Ghost.Expand.padProduct
#print axioms Ghost.Expand.padLow
#print axioms Ghost.Expand.padAuxiliaries
#print axioms Ghost.Expand.padProgress
#print axioms Ghost.Expand.validPadStep
#print axioms Ghost.Expand.generatedPad
#print axioms Ghost.Expand.emptyPadding
