import SideConditions

namespace Ghost.Amounts

def wired (x : Parts) (i : Nat) :=
  lowFlag x i + (highFlag x i + highFlag x i)

theorem asWired (x : Parts) {i : Nat} (hi : i < 6) :
    pair (bytes32 x.pay) i + limb x.rest i + pair (bytes32 x.fee) i + wired x i =
      limb x.sum i + 65536 * wired x (i+1) := by
  rw [bytePair _ _ hi,bytePair _ _ hi,wired,wired,together,together,onePlace]

theorem firstPlace (x : Parts) :
    pair (bytes32 x.pay) 0 + limb x.rest 0 + pair (bytes32 x.fee) 0 =
      limb x.sum 0 + 65536 * wired x 1 := by
  have eq := asWired x (show 0 < 6 by decide)
  have h : wired x 0 = 0 := (together x 0).trans (initial x)
  rw [h,Nat.add_zero] at eq
  exact eq

theorem lastPlace (x : Parts) (enough : x.sum < 2^96) :
    pair (bytes32 x.pay) 5 + limb x.rest 5 + pair (bytes32 x.fee) 5 + wired x 5 =
      limb x.sum 5 := by
  have eq := asWired x (show 5 < 6 by decide)
  have h : wired x (5+1) = 0 := (together x 6).trans (limit enough)
  rw [h,Nat.mul_zero,Nat.add_zero] at eq
  exact eq

/-- All six goals are the evaluator's generated equations. The numeral
    offsets select bytes and wires definitionally. -/
theorem wires (x : Parts) (enough : x.sum < 2^96) :
    Equations (pub x) (grid x 0) := by
  constructor <;> simp [grid,pub]
  · simpa [pair,wired] using congrArg (· % modulus) (firstPlace x)
  · simpa [pair,wired] using congrArg (· % modulus) (asWired x (show 1 < 6 by decide))
  · simpa [pair,wired] using congrArg (· % modulus) (asWired x (show 2 < 6 by decide))
  · simpa [pair,wired] using congrArg (· % modulus) (asWired x (show 3 < 6 by decide))
  · simpa [pair,wired] using congrArg (· % modulus) (asWired x (show 4 < 6 by decide))
  · simpa [pair,wired] using congrArg (· % modulus) (lastPlace x enough)

theorem constructed (x : Parts) (enough : x.sum < 2^96) :
    Satisfies (pub x) (grid x) := assemble x enough (wires x enough)

end Ghost.Amounts

#print axioms Ghost.Amounts.asWired
#print axioms Ghost.Amounts.firstPlace
#print axioms Ghost.Amounts.lastPlace
#print axioms Ghost.Amounts.wires
#print axioms Ghost.Amounts.constructed
