import Conservation

namespace Ghost.Amounts

def high (n i : Nat) := n / 65536^i
def limb (n i : Nat) := high n i % 65536

theorem descend (n i : Nat) : high n (i+1) = high n i / 65536 := by
  rw [high,high,Nat.pow_succ,Nat.div_div_eq_div_mul]

theorem decompose (n i : Nat) : high n i = limb n i + 65536 * high n (i+1) := by
  rw [descend,limb,Nat.mod_add_div]

theorem smallLimb (n i : Nat) : limb n i < 65536 :=
  Nat.mod_lt _ (by decide)

theorem afterSix {n} (bound : n < 2^96) : high n 6 = 0 :=
  Nat.div_eq_of_lt bound

structure Parts where
  pay : Nat
  rest : Nat
  fee : Nat
  deriving DecidableEq

def Parts.sum (x : Parts) := x.pay + x.rest + x.fee

def into (x : Parts) (i : Nat) := high x.sum i - (high x.pay i + high x.rest i + high x.fee i)

theorem initial (x : Parts) : into x 0 = 0 := by
  simp [into,high,Parts.sum]

/-- At every column the excess of the quotient of the sum over the
    sum of the three quotients is the incoming carry. -/
theorem bounded (x : Parts) (i : Nat) :
    high x.sum i = high x.pay i + high x.rest i + high x.fee i + into x i ∧
    into x i ≤ 2 := by
  induction i with
  | zero => simp [initial,high,Parts.sum]
  | succ i ih =>
    rw [descend,descend,descend,descend]
    simp only [into, descend] at *
    omega

theorem limit {x : Parts} (bound : x.sum < 2^96) : into x 6 = 0 := by
  simp [into,afterSix bound]

theorem onePlace (x : Parts) (i : Nat) :
    limb x.pay i + limb x.rest i + limb x.fee i + into x i =
      limb x.sum i + 65536 * into x (i+1) := by
  have a := (bounded x i).1
  rw [decompose x.sum,decompose x.pay,decompose x.rest,decompose x.fee,
    (bounded x (i+1)).1] at a
  omega

def lowFlag (x : Parts) (i : Nat) := into x i % 2
def highFlag (x : Parts) (i : Nat) := into x i / 2

theorem firstFlag (x : Parts) (i : Nat) : lowFlag x i < 2 :=
  Nat.mod_lt _ (by decide)

theorem nextFlag (x : Parts) (i : Nat) : highFlag x i < 2 := by
  have := (bounded x i).2
  unfold highFlag
  omega

theorem separate (x : Parts) (i : Nat) : lowFlag x i * highFlag x i = 0 := by
  have := (bounded x i).2
  have h : into x i = 0 ∨ into x i = 1 ∨ into x i = 2 := by omega
  rcases h with h|h|h <;> simp [lowFlag,highFlag,h]

theorem together (x : Parts) (i : Nat) :
    lowFlag x i + (highFlag x i + highFlag x i) = into x i := by
  unfold lowFlag highFlag
  omega

end Ghost.Amounts

#print axioms Ghost.Amounts.descend
#print axioms Ghost.Amounts.decompose
#print axioms Ghost.Amounts.smallLimb
#print axioms Ghost.Amounts.afterSix
#print axioms Ghost.Amounts.initial
#print axioms Ghost.Amounts.bounded
#print axioms Ghost.Amounts.limit
#print axioms Ghost.Amounts.onePlace
#print axioms Ghost.Amounts.firstFlag
#print axioms Ghost.Amounts.nextFlag
#print axioms Ghost.Amounts.separate
#print axioms Ghost.Amounts.together
