import HintFields

namespace Ghost.Hint

variable {d : Values}

theorem signFlag (f : Fields d) (e : Enabled d) :
    d.pos = if lower d > 0 then 1 else 0 := by
  have small := lowerBound f e
  have fit := f.distance
  have expr : (d.distance - d.pos * (lower d - 1) - (1 - d.pos) * (-lower d)) %
      (modulus : Int) = 0 := e.sign
  unfold half at small
  unfold modulus at expr
  rcases f.pos with off|on
  · rw [off,Int.zero_mul,Int.sub_zero,Int.sub_zero,Int.one_mul] at expr
    split <;> omega
  · rw [on,Int.one_mul,Int.sub_self,Int.zero_mul] at expr
    split <;> omega

theorem signedDistance (f : Fields d) (e : Enabled d) :
    d.distance = if lower d > 0 then lower d - 1 else -lower d := by
  have small := lowerBound f e
  have fit := f.distance
  have expr : (d.distance - d.pos * (lower d - 1) - (1 - d.pos) * (-lower d)) %
      (modulus : Int) = 0 := e.sign
  unfold half at small
  unfold modulus at expr
  rw [signFlag f e] at expr
  split <;> rename_i test
  · rw [if_pos test,Int.one_mul,Int.sub_self,Int.zero_mul] at expr
    omega
  · rw [if_neg test,Int.zero_mul,Int.sub_zero,Int.sub_zero,Int.one_mul] at expr
    omega

theorem rawRange (f : Fields d) (e : Enabled d) :
    -1 ≤ raw d ∧ raw d ≤ 44 := by
  have := upperBound f e
  have p := f.pos
  unfold isBit at p
  unfold raw
  rcases f.hint with h|h <;> rw [h] <;> simp only [Int.zero_mul,Int.one_mul] <;> omega

def carry (d : Values) := if d.wrap = modulus - 1 then (-1 : Int) else d.wrap

theorem reduced (f : Fields d) (e : Enabled d) :
    d.result = raw d + carry d * 44 := by
  have got := resultBound f e
  have source := rawRange f e
  have expr : (d.result - raw d - d.wrap * 44) % (modulus : Int) = 0 := e.adjusted
  have split := wrapRange f.wrap e.carry
  unfold carry
  unfold modulus at *
  split <;> omega

theorem correction (f : Fields d) (e : Enabled d) :
    carry d = if raw d < 0 then 1 else if raw d ≥ 44 then -1 else 0 := by
  have := resultBound f e
  have := rawRange f e
  have := reduced f e
  split
  · omega
  · split <;> omega

theorem residue (f : Fields d) (e : Enabled d) :
    d.result = raw d % 44 := by
  have := resultBound f e
  have := reduced f e
  omega

theorem topCase (f : Fields d) (e : Enabled d) (last : d.high = 44) :
    upper d = 0 ∧ lower d = low d - 1 := by
  unfold lower upper
  rw [lastFlag f e,if_pos last,last]
  exact ⟨rfl,rfl⟩

theorem normalCase (f : Fields d) (e : Enabled d) (usual : d.high ≠ 44) :
    upper d = d.high ∧ lower d = low d := by
  unfold lower upper
  rw [lastFlag f e,if_neg usual]
  simp

end Ghost.Hint

#print axioms Ghost.Hint.signFlag
#print axioms Ghost.Hint.signedDistance
#print axioms Ghost.Hint.rawRange
#print axioms Ghost.Hint.reduced
#print axioms Ghost.Hint.correction
#print axioms Ghost.Hint.residue
#print axioms Ghost.Hint.topCase
#print axioms Ghost.Hint.normalCase
