import HintArithmetic

namespace Ghost.Hint

-- Integer specification of the two operations in mldsa/native.rs.
def centered (z : Int) :=
  if z % (2*half) > half then z % (2*half) - 2*half else z % (2*half)

def decompose (w : Int) : Int × Int :=
  let z := w % q
  let b := centered z
  if z - b = q - 1 then (0,b-1) else ((z-b)/(2*half),b)

def useHint (h w : Int) : Int :=
  let (a,b) := decompose w
  let m := (q - 1) / (2*half)
  if h = 1 ∧ b > 0 then (a+1) % m
  else if h = 1 then (a+m-1) % m
  else a

theorem parameters : (q - 1) = 44 * (2*half) ∧ (q - 1) / (2*half) = 44 := by decide

theorem centeredUnique {a b z : Int} (lo : -half < b) (hi : b ≤ half)
    (given : z = a * 190464 + b) : centered z = b := by
  unfold centered
  unfold half at *
  change (if z % 190464 > 95232 then z % 190464 - 190464 else z % 190464) = b
  split <;> omega

theorem parts {a b w : Int} (lo : -half < b) (hi : b ≤ half)
    (given : w % q = a * 190464 + b) :
    decompose w = if a = 44 then (0,b-1) else (a,b) := by
  unfold decompose
  dsimp only
  rw [centeredUnique lo hi given]
  unfold half q at *
  have eq : w % 8380417 - b = 8380417 - 1 ↔ a = 44 := by omega
  simp only [eq]
  split
  · rfl
  · congr 1
    change (w % 8380417 - b) / 190464 = a
    omega

variable {d : Values}

theorem standard (f : Fields d) (e : Enabled d) (lo : 0 ≤ incoming d) (hi : incoming d < q) :
    decompose (incoming d) = (upper d,lower d) := by
  have range := lowBound f e
  have value := (Int.emod_eq_of_lt lo hi).trans (beforeReduction d)
  rw [parts range.1 range.2.1 value]
  split
  · rename_i last
    rw [(topCase f e last).1,(topCase f e last).2]
  · rename_i usual
    rw [(normalCase f e usual).1,(normalCase f e usual).2]

theorem beyond (f : Fields d) (e : Enabled d) (hi : q ≤ incoming d) :
    decompose (incoming d) = (upper d,lower d) := by
  have a := highBound f e
  have b := lowBound f e
  have value := beforeReduction d
  unfold half q at *
  have last : d.high = 44 := by omega
  have relation : incoming d % q = 0 * 190464 + (low d - 1) := by unfold q; omega
  rw [parts (by unfold half; omega) (by unfold half; omega) relation,
    (topCase f e last).1,(topCase f e last).2,if_neg (by decide)]

theorem below (f : Fields d) (e : Enabled d) (lo : incoming d < 0) :
    decompose (incoming d) = (upper d,lower d) := by
  have a := highBound f e
  have b := lowBound f e
  have value := beforeReduction d
  unfold half at b
  have zero : d.high = 0 := by omega
  have usual : d.high ≠ 44 := by omega
  have relation : incoming d % q = 44 * 190464 + (low d + 1) := by unfold q; omega
  rw [parts (by unfold half; omega) (by unfold half; omega) relation,
    (normalCase f e usual).1,(normalCase f e usual).2,zero,if_pos rfl]
  simp

theorem matchesDecompose (f : Fields d) (e : Enabled d) :
    decompose (incoming d) = (upper d,lower d) := by
  by_cases small : incoming d < 0
  · exact below f e small
  by_cases high : q ≤ incoming d
  · exact beyond f e high
  exact standard f e (by omega) (by omega)

end Ghost.Hint

#print axioms Ghost.Hint.parameters
#print axioms Ghost.Hint.centeredUnique
#print axioms Ghost.Hint.parts
#print axioms Ghost.Hint.standard
#print axioms Ghost.Hint.beyond
#print axioms Ghost.Hint.below
#print axioms Ghost.Hint.matchesDecompose
