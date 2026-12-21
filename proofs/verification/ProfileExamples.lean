import ProfileTrail

namespace Ghost.Variants

-- Small arithmetic witnesses. These exercise the exact coordinates and
-- selectors of the projection, not hash evaluation or proof acceptance.
def samplePub (l : Layout) : Word := fun i =>
  if i = l.payout+31 then 3 else if i = l.fee+31 then 1 else 0

def sampleGrid (l : Layout) : Trace := fun r c =>
  if c = 3802 then (if l.empty then 4 else 8)
  else if c = 3808 then (if l.empty then 0 else 4)
  else if c ≥ 3802 then 0
  else if r = l.inputAt ∧ c = (if l.empty then 3355 else 3356) then 1
  else if r = l.changeAt ∧ c = 3355 ∧ !l.empty then 1 else 0

private theorem small (l : Layout) (r c) : sampleGrid l r c ≤ 8 := by
  unfold sampleGrid
  repeat' first | split | decide

private theorem permanent (l : Layout) (r c) (hc : 3802 ≤ c) :
    sampleGrid l r c = sampleGrid l 0 c := by
  simp only [sampleGrid,if_pos hc]

private theorem privateSample {l : Layout} {r base}
    (high : ∀ i : Fin 20, hidden (sampleGrid l) r i % modulus = 0)
    (ties : ∀ j : Fin 6, pair (hidden (sampleGrid l) r) j % modulus =
      sampleGrid l r (base + j.val) % modulus) :
    PrivateRow (sampleGrid l) r base := by
  refine ⟨?_, fun i hi => high ⟨i,hi⟩, fun j hj => ties ⟨j,hj⟩⟩
  intro i hi k hk
  have less : 3105 + 8 * i + k < 3802 := by omega
  unfold bit sampleGrid
  simp only [if_neg (show 3105+8*i+k ≠ 3802 by omega), if_neg (show 3105+8*i+k ≠ 3808 by omega),
    if_neg (show ¬ 3105+8*i+k ≥ 3802 by omega)]
  repeat' first | split | decide

private theorem prepare (l : Layout) (good : Placed l)
    (input : PrivateRow (sampleGrid l) l.inputAt 3802)
    (change : PrivateRow (sampleGrid l) l.changeAt 3808)
    (rows : if l.empty then PolicyRows (samplePub l) (sampleGrid l 0)
            else Equations (samplePub l) (sampleGrid l 0)) :
    Projected l (samplePub l) (sampleGrid l) := by
  unfold Placed at good
  have zero : ∀ c, 3814 ≤ c → sampleGrid l 0 c = 0 := by
    intro c hc
    simp [sampleGrid, show c ≠ 3802 by omega, show c ≠ 3808 by omega, show c ≥ 3802 by omega]
  refine ⟨?_, ?_, input, change, ?_, ?_, ?_, ?_, ?_, rows, ?_⟩
  · intro i _
    unfold samplePub
    repeat' first | split | decide
  · intro r _ c _
    exact Nat.lt_of_le_of_lt (small l r c) (by decide)
  · intro r _ c hc _
    exact (permanent l (r+1) c hc).trans (permanent l r c hc).symm
  · intro i hi
    unfold samplePub
    repeat' first | split | omega
  · intro i hi
    unfold samplePub
    repeat' first | split | omega
  · intro i _
    rw [zero _ (by omega)]
    unfold bit
    decide
  · intro i _
    rw [zero _ (by omega),zero _ (by omega)]
    decide
  · intro isPolicy j hj
    simp [sampleGrid, isPolicy, show 3808+j ≠ 3802 by omega, show 3808+j ≥ 3802 by omega]

set_option maxRecDepth 8192

theorem sampleOrdinary : Projected ordinary (samplePub ordinary) (sampleGrid ordinary) := by
  apply prepare _ positions.1
  · apply privateSample <;> decide
  · apply privateSample <;> decide
  · change Equations _ _
    constructor <;> decide

theorem sampleLegacy : Projected legacy (samplePub legacy) (sampleGrid legacy) := by
  apply prepare _ positions.2.1
  · apply privateSample <;> decide
  · apply privateSample <;> decide
  · change Equations _ _
    constructor <;> decide

theorem samplePolicy : Projected policy (samplePub policy) (sampleGrid policy) := by
  apply prepare _ positions.2.2.1
  · apply privateSample <;> decide
  · apply privateSample <;> decide
  · change PolicyRows _ _
    constructor <;> decide

theorem sampleScale : Projected scale (samplePub scale) (sampleGrid scale) := sampleOrdinary

theorem mixedExample : Trail 8 6 2 0 := by
  have a := Trail.add (k := .escrow) samplePolicy (.stop _)
  rw [show amount (hidden (sampleGrid policy) Kind.escrow.layout.inputAt) =
      amount (hidden (sampleGrid legacy) Kind.old.layout.changeAt) by decide +kernel] at a
  have b := Trail.add (k := .old) sampleLegacy a
  have value : ∀ (x y z w : Nat), (x = 8 ∧ y = 6 ∧ z = 2 ∧ w = 0) → Trail x y z w → Trail 8 6 2 0 := by
    rintro _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩ h
    exact h
  exact value _ _ _ _ (by decide +kernel) b

theorem payWithChange : ∃ p t, Satisfies p t ∧ 0 < amount (published p 163) ∧
    0 < amount (hidden t 984) ∧ 0 < amount (published p 195) :=
  ⟨_, _, normalize positions.1 ordinaryAligned sampleOrdinary, by decide, by decide, by decide⟩

end Ghost.Variants

#print axioms Ghost.Variants.sampleOrdinary
#print axioms Ghost.Variants.sampleLegacy
#print axioms Ghost.Variants.samplePolicy
#print axioms Ghost.Variants.sampleScale
#print axioms Ghost.Variants.mixedExample
#print axioms Ghost.Variants.payWithChange
