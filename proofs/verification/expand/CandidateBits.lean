import ExpandEquations

namespace Ghost.Expand
open Ghost.Hint

structure Bounded (d : Cells) : Prop where
  data : ∀ i < 24, inField (d.data i)
  products : ∀ i < 9, inField (top d i)
  nz : inField d.nz
  act : inField d.act
  endBit : inField d.endBit
  after : inField d.after

structure Correct (d : Cells) (count done : Int) : Prop where
  fields : Bounded d
  equations : Constraints d count done

def consecutive (d : Cells) (k : Nat) := ∀ i, 13 ≤ i → i ≤ 14+k → d.data i = 1

variable {d : Cells} {n b : Int}

theorem bitField {x : Int} (bit : isBit x) : inField x := by
  unfold isBit at bit
  unfold inField modulus
  omega

theorem sameResidue {x y : Int} (a : inField x) (b : inField y)
    (same : (x-y) % (modulus : Int) = 0) : x = y := by
  unfold inField at *
  unfold modulus at *
  omega

theorem isProduct {x y : Int} (a : isBit x) (b : isBit y) : isBit (x*y) := by
  rcases a with p|p <;> rcases b with q|q <;> simp [p,q,isBit]

theorem equalsOne {x y : Int} (a : isBit x) (b : isBit y) : x*y = 1 ↔ x = 1 ∧ y = 1 := by
  rcases a with p|p <;> rcases b with q|q <;> simp [p,q]

theorem Correct.bit (ok : Correct d n b) (i : Nat) (lt : i < 24) : isBit (d.data i) :=
  bitRange (ok.fields.data i lt) (ok.equations.bits i lt)

theorem lowRange (ok : Correct d n b) : 0 ≤ low d ∧ low d < 8192 :=
  width (fun _ lt => ok.bit _ (by omega))

theorem candidateRange (ok : Correct d n b) : 0 ≤ value d ∧ value d < 8388608 :=
  width (fun _ lt => ok.bit _ (by omega))

theorem lowFlag (ok : Correct d n b) : d.nz = if low d = 0 then 0 else 1 := by
  have bounds := lowRange ok
  have flag : isBit d.nz := bitRange ok.fields.nz ok.equations.nonzero
  split
  · rename_i z
    have eq := ok.equations.lowPositive
    rw [z,Int.zero_mul] at eq
    unfold isBit at flag
    unfold modulus at eq
    omega
  · have eq := fieldProduct ok.equations.lowZero
    unfold isBit at flag
    unfold modulus at eq
    omega

theorem partialProduct (ok : Correct d n b) {k : Nat} (size : k < 9) :
    isBit (top d k) ∧ (top d k = 1 ↔ consecutive d k) := by
  induction k with
  | zero =>
    have x := ok.bit 13 (by decide)
    have y := ok.bit 14 (by decide)
    rw [sameResidue (ok.fields.products _ size) (bitField (isProduct x y)) ok.equations.initial]
    refine ⟨isProduct x y,?_⟩
    rw [equalsOne x y]
    constructor
    · intro h i lo hi
      have : i = 13 ∨ i = 14 := by omega
      rcases this with e|e <;> subst i <;> simp [h]
    · intro h
      exact ⟨h 13 (by decide) (by decide),h 14 (by decide) (by decide)⟩
  | succ k ih =>
    have x := ih (by omega)
    have y := ok.bit (15+k) (by omega)
    rw [sameResidue (ok.fields.products _ size) (bitField (isProduct x.1 y))
      (ok.equations.progress k (by omega))]
    refine ⟨isProduct x.1 y,?_⟩
    rw [equalsOne x.1 y,x.2]
    constructor
    · intro h i lo hi
      by_cases last : i = 15+k
      · rw [last]; exact h.2
      · exact h.1 i lo (by omega)
    · intro h
      exact ⟨fun i lo hi => h i lo (by omega),h (15+k) (by omega) (by omega)⟩

theorem finalProduct (ok : Correct d n b) :
    top d 8 = 1 ↔ ∀ i, 13 ≤ i → i < 23 → d.data i = 1 := by
  have fact := partialProduct ok (by decide : 8 < 9)
  exact ⟨fun h i lo hi => fact.2.mp h i lo (by omega),
         fun h => fact.2.mpr (fun i lo hi => h i lo (by omega))⟩

end Ghost.Expand

#print axioms Ghost.Expand.bitField
#print axioms Ghost.Expand.sameResidue
#print axioms Ghost.Expand.isProduct
#print axioms Ghost.Expand.equalsOne
#print axioms Ghost.Expand.Correct.bit
#print axioms Ghost.Expand.lowRange
#print axioms Ghost.Expand.candidateRange
#print axioms Ghost.Expand.lowFlag
#print axioms Ghost.Expand.partialProduct
#print axioms Ghost.Expand.finalProduct
