import HintAssign

namespace Ghost.Hint

variable {d : Values} {x a u h : Int} {r : Row} {s k : Nat}

theorem assignment (alo : 0 ≤ a) (ahi : a ≤ 44) (ulo : 0 ≤ u) (uhi : u ≤ 190463)
    (bit : isBit h) : Fields (assign a u h) := by
  have bound := validOffset a ulo uhi
  have e : isBit (edge a) := by unfold edge isBit; split <;> omega
  have p : isBit (direction (offset a u)) := by unfold direction isBit; split <;> omega
  refine ⟨?_,?_,e,?_,?_,p,validDistance bound.1 bound.2,bit,correctionField _,?_,?_⟩
  all_goals dsimp [assign]; omega

theorem enabledAssignment (alo : 0 ≤ a) (ahi : a ≤ 44) (u : Int)
    (bit : isBit h) : Enabled (assign a u h) := by
  have range := unwrappedRange alo ahi u bit
  refine ⟨?_,edgeIdentity a,(inverseCell alo ahi).2,?_,distanceIdentity (offset a u),
    correctionIdentity _,resultIdentity range.1 range.2,?_⟩
  all_goals dsimp [assign]; unfold modulus; omega

def digit (x : Int) (i : Nat) : Int := ↑(x.toNat / 2^i % 2)

theorem digitBit (x : Int) (i : Nat) : isBit (digit x i) := by
  unfold digit isBit
  omega

theorem bitSum (ok : ∀ i < k, r (s+i) = digit x i) :
    packed r s k = ↑(x.toNat % 2^k) := by
  induction k with
  | zero => simp [packed,Nat.mod_one]
  | succ k ih =>
    rw [packed,ih (fun j lt => ok j (by omega)),ok k (by omega),Nat.pow_succ,
      Nat.mod_mul,Nat.mul_comm (2^k),Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
    rfl

theorem restore (lo : 0 ≤ x) (hi : x < 2^k)
    (ok : ∀ i < k, r (s+i) = digit x i) : packed r s k = x := by
  have bound : x.toNat < 2^k := by
    apply Int.ofNat_lt.mp
    rw [Int.natCast_pow, Int.toNat_of_nonneg lo]
    exact hi
  rw [bitSum ok,Nat.mod_eq_of_lt bound,Int.toNat_of_nonneg lo]

def writeCells (d : Values) : Row := fun i =>
  if i < 6 then digit d.high i else
  if i < 12 then digit d.room (i-6) else
  if i = 12 then d.last else
  if i = 13 then d.inv else
  if i < 32 then digit d.shifted (i-14) else
  if i < 50 then digit d.slack (i-32) else
  if i = 50 then d.pos else
  if i < 68 then digit d.distance (i-51) else
  if i = 68 then d.hint else
  if i = 69 then d.wrap else
  if i < 76 then digit d.result (i-70) else
  digit d.remaining (i-76)

theorem writtenBits (f : Fields d) (i : Nat) (inv : i ≠ 13) (wrap : i ≠ 69) :
    isBit (writeCells d i) := by
  simp only [writeCells,if_neg inv,if_neg wrap]
  repeat' first | exact digitBit _ _ | exact f.last | exact f.pos | exact f.hint | split

theorem writtenField (f : Fields d) (inv : inField d.inv) (i : Nat) :
    inField (writeCells d i) := by
  by_cases a : i = 13
  · subst i; exact inv
  by_cases b : i = 69
  · subst i; exact f.wrap
  have := writtenBits f i a b
  unfold isBit at this
  unfold inField modulus
  omega

theorem writtenAssertions (f : Fields d) : bitCells (writeCells d) := by
  intro i _ inv wrap
  rcases writtenBits f i inv wrap with bit|bit <;> rw [bit] <;> decide

end Ghost.Hint

#print axioms Ghost.Hint.assignment
#print axioms Ghost.Hint.enabledAssignment
#print axioms Ghost.Hint.digitBit
#print axioms Ghost.Hint.bitSum
#print axioms Ghost.Hint.restore
#print axioms Ghost.Hint.writtenBits
#print axioms Ghost.Hint.writtenField
#print axioms Ghost.Hint.writtenAssertions
