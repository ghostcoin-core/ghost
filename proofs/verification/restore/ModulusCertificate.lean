import WordPair

namespace Ghost.PIR

-- A certificate for the one published restore modulus.
-- The kernel checks these small powers at their reduced sizes.
def period : Nat := 67092480
def witness : Nat := 700039152275024

def checkPower : Nat → Nat → Nat
  | 0, _ => 1
  | fuel+1, e =>
    let x := checkPower fuel (e/2)
    ((x*x % q) * (witness^(e%2))) % q

theorem powerChecked {fuel e : Nat} (enough : e < 2^fuel) :
    checkPower fuel e = witness^e % q := by
  induction fuel generalizing e with
  | zero =>
    rw [Nat.pow_zero] at enough
    have eq : e = 0 := by omega
    subst e
    rw [checkPower,Nat.pow_zero,Nat.mod_eq_of_lt (by decide : 1 < q)]
  | succ fuel ih =>
    rw [Nat.pow_succ] at enough
    rw [checkPower,ih (by omega : e/2 < 2^fuel)]
    have part : ((witness^(e/2) % q)*(witness^(e/2) % q)) % q =
        witness^(2*(e/2)) % q := by
      rw [← Nat.mul_mod,← Nat.pow_add,Nat.two_mul]
    rw [part,Nat.mod_mul_mod,← Nat.pow_add,Nat.div_add_mod]

def testExponent (p : Nat) := checkPower 26 (period/p)

def smallFactor (p : Nat) := p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13

theorem testVector :
    checkPower 26 period = 1 ∧
    ∀ p : Fin 14, (p.val = 2 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 7 ∨ p.val = 13) →
      1 < testExponent p.val ∧ Nat.gcd q (testExponent p.val - 1) = 1 := by
  decide +kernel

theorem fixedCertificate {p : Nat} (ok : smallFactor p) :
    1 < testExponent p ∧ Nat.gcd q (testExponent p - 1) = 1 := by
  unfold smallFactor at ok
  exact testVector.2 ⟨p,by omega⟩ ok

theorem certificatePower : witness^period % q = 1 :=
  (powerChecked (by decide : period < 2^26)).symm.trans testVector.1

theorem testPower (p : Nat) : witness^(period/p) % q = testExponent p := by
  have limit : period/p < 2^26 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  exact (powerChecked limit).symm

variable {d p : Nat}

theorem verifiedPeriod (size : 1 < d) (dv : d ∣ q) :
    witness^period % d = 1 := by
  rw [← Nat.mod_mod_of_dvd _ dv,certificatePower,Nat.mod_eq_of_lt size]

theorem different (size : 1 < d) (dv : d ∣ q) (ok : smallFactor p) :
    witness^(period/p) % d ≠ 1 := by
  intro eq
  rw [← Nat.mod_mod_of_dvd _ dv,testPower] at eq
  have test := fixedCertificate ok
  have h : d ∣ testExponent p - 1 := by
    have decomposition := Nat.mod_add_div (testExponent p) d
    rw [eq] at decomposition
    exact ⟨testExponent p/d,by omega⟩
  have small := Nat.dvd_gcd dv h
  rw [test.2,Nat.dvd_one] at small
  omega

end Ghost.PIR

#print axioms Ghost.PIR.powerChecked
#print axioms Ghost.PIR.testVector
#print axioms Ghost.PIR.fixedCertificate
#print axioms Ghost.PIR.certificatePower
#print axioms Ghost.PIR.testPower
#print axioms Ghost.PIR.verifiedPeriod
#print axioms Ghost.PIR.different
