import HintCorrect

namespace Ghost.Hint

def edge (a : Int) : Int := if a = 44 then 1 else 0
def reciprocal (a : Int) : Int := auxiliaries[a.toNat]?.getD 0
def offset (a u : Int) := u - 95231 - edge a
def direction (x : Int) : Int := if x > 0 then 1 else 0
def magnitude (x : Int) := if x > 0 then x - 1 else -x
def unwrapped (a u h : Int) := a - edge a * 44 + h * (direction (offset a u) * 2 - 1)
def correctionValue (t : Int) : Int :=
  if t < 0 then 1 else if t ≥ 44 then (modulus : Int) - 1 else 0

def assign (a u h : Int) : Values :=
  let b := offset a u
  let t := unwrapped a u h
  ⟨a,44-a,edge a,reciprocal a,u,190463-u,direction b,magnitude b,h,
   correctionValue t,t % 44,43 - t % 44⟩

theorem reciprocalTable : ∀ i : Fin 45,
    inField (reciprocal i.val) ∧
      (edge i.val - 1 + (i.val - (44 : Int)) * reciprocal i.val) % (modulus : Int) = 0 := by
  unfold inField
  decide +kernel

variable {a u h t x : Int}

theorem inverseCell (alo : 0 ≤ a) (ahi : a ≤ 44) :
    inField (reciprocal a) ∧ (edge a - 1 + (a-44)*reciprocal a) % (modulus : Int) = 0 := by
  have value := reciprocalTable ⟨a.toNat,by omega⟩
  simpa only [Int.toNat_of_nonneg alo] using value

theorem unwrappedRange (alo : 0 ≤ a) (ahi : a ≤ 44) (u : Int) (bit : isBit h) :
    -1 ≤ unwrapped a u h ∧ unwrapped a u h ≤ 44 := by
  unfold unwrapped direction edge
  rcases bit with e|e <;> rw [e] <;> simp only [Int.zero_mul,Int.one_mul] <;> split <;> first | omega | (split <;> omega)

theorem validOffset (a : Int) (ulo : 0 ≤ u) (uhi : u ≤ 190463) :
    -95232 ≤ offset a u ∧ offset a u ≤ 95232 := by
  unfold offset edge
  split <;> omega

theorem validDistance (lo : -95232 ≤ x) (hi : x ≤ 95232) :
    0 ≤ magnitude x ∧ magnitude x < 131072 := by
  unfold magnitude
  split <;> omega

theorem distanceIdentity (x : Int) :
    (magnitude x - direction x * (x - 1) - (1-direction x)*(-x)) % (modulus : Int) = 0 := by
  unfold magnitude direction
  split <;> simp

theorem edgeIdentity (a : Int) : (a - 44) * edge a % (modulus : Int) = 0 := by
  unfold edge
  split <;> simp_all

theorem correctionIdentity (t : Int) :
    (correctionValue t * (correctionValue t - 1) * (correctionValue t + 1))
      % (modulus : Int) = 0 := by
  unfold correctionValue
  split
  · decide
  · split <;> decide

theorem resultIdentity (lo : -1 ≤ t) (hi : t ≤ 44) :
    (t % 44 - t - correctionValue t * 44) % (modulus : Int) = 0 := by
  unfold correctionValue modulus
  split
  · omega
  · split <;> omega

theorem correctionField (t : Int) : inField (correctionValue t) := by
  unfold inField correctionValue modulus
  split
  · omega
  · split <;> omega

end Ghost.Hint

#print axioms Ghost.Hint.reciprocalTable
#print axioms Ghost.Hint.inverseCell
#print axioms Ghost.Hint.unwrappedRange
#print axioms Ghost.Hint.validOffset
#print axioms Ghost.Hint.validDistance
#print axioms Ghost.Hint.distanceIdentity
#print axioms Ghost.Hint.edgeIdentity
#print axioms Ghost.Hint.correctionIdentity
#print axioms Ghost.Hint.resultIdentity
#print axioms Ghost.Hint.correctionField
