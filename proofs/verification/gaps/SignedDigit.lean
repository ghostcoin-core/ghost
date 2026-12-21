import ByteSubtract

namespace Ghost.Borrow
open Opening

/-- Signed intermediate used by the 32-byte subtraction loop. -/
def delta (a b carry : Nat) : Int := (a : Int) - b - carry

theorem signedStep {a b carry : Nat} (x : a < 256) (y : b < 256) (z : carry ≤ 1) :
    -256 ≤ delta a b carry ∧ delta a b carry ≤ 255 ∧
    (delta a b carry < 0 ↔ a < b + carry) ∧
    (delta a b carry % 256).toNat =
      a + 256 * (if a < b + carry then 1 else 0) - (b+carry) := by
  unfold delta
  split <;> omega

theorem signedDigit {a b : Word} (x : Bytes32 a) (y : Bytes32 b) (i : Nat) (hi : i < 32) :
    let d := delta (a i) (b i) (bIn (flags a b) (i+1))
    (-256 : Int) ≤ d ∧ d ≤ 255 ∧ (flags a b i = 1 ↔ d < 0) ∧ (d % 256).toNat = differences a b i := by
  obtain ⟨lower,upper,borrow,eq⟩ := signedStep (x i hi) (y i hi) (isSmall a b (i+1))
  refine ⟨lower,upper,?_,?_⟩
  · rw [asFlag _ _ _ hi,borrow]
    split <;> simp_all
  · rw [differences,asFlag _ _ _ hi]
    exact eq

end Ghost.Borrow

#print axioms Ghost.Borrow.signedStep
#print axioms Ghost.Borrow.signedDigit
