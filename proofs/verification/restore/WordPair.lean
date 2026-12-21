import Std
import Parameters

namespace Ghost.PIR

def base : Nat := 2^wordBits
def response : Nat := 2^responseBits
def storage : Nat := base * base

structure Pair where
  high : Nat
  low : Nat
  deriving DecidableEq

def join (x : Pair) := x.high * base + x.low
def splitAtWord (x : Nat) : Pair := ⟨x / base,x % base⟩
def fits (x : Pair) := x.high < base ∧ x.low < base
def mul64 (a b : Nat) := splitAtWord (a*b)
def add64 (a b : Nat) := splitAtWord (a+b)
def div64 (x : Pair) (byWord : Nat) : Nat × Nat := (join x / byWord,join x % byWord)
def validDiv (x : Pair) := fits x ∧ x.high < q

theorem constants :
    q = 2^bitsQ - 16383 ∧ q % (2*n) = 1 ∧ n = 2^logN ∧
    bytesPerCell = n*pBits/8 ∧ scale = q / 2^pBits ∧ mask = response - 1 ∧
    maxRows = maxCols ∧ maxCols = 2^14 ∧ wordBits = 64 := by decide

theorem sizes :
    base = 18446744073709551616 ∧ storage = 2^128 ∧
    response = 268435456 ∧ 2*q < base ∧ q < 2^50 ∧ 0 < q := by decide

theorem positive : 0 < base := by decide
theorem qPositive : 0 < q := by decide
theorem qFits : q < base := by decide
theorem responseFits : response < 2^32 ∧ response < q := by decide

variable {x y a b : Nat} {u v : Pair}

theorem joined (x : Nat) : join (splitAtWord x) = x := by
  unfold join splitAtWord
  exact Nat.div_add_mod' x base

theorem pairBound (ok : fits u) : join u < storage := by
  unfold join storage
  have step : (u.high+1)*base ≤ base*base := Nat.mul_le_mul_right _ ok.1
  rw [Nat.succ_mul] at step
  have := ok.2
  omega

theorem fitsSplit (small : x < storage) : fits (splitAtWord x) :=
  ⟨(Nat.div_lt_iff_lt_mul positive).mpr small,Nat.mod_lt _ positive⟩

theorem recoverPair (ok : fits u) : splitAtWord (join u) = u := by
  have rem : u.low % base = u.low := Nat.mod_eq_of_lt ok.2
  have quot : u.low / base = 0 := Nat.div_eq_of_lt ok.2
  unfold splitAtWord join
  rw [Nat.mul_add_mod_self_right,rem,Nat.mul_comm u.high,Nat.mul_add_div positive,quot,Nat.add_zero]

theorem determines (f : fits u) (g : fits v) (same : join u = join v) : u = v := by
  rw [← recoverPair f,← recoverPair g,same]

theorem division (ok : validDiv u) :
    (div64 u q).1 < base ∧ (div64 u q).2 < q ∧
      (div64 u q).1*q + (div64 u q).2 = join u := by
  have bound := Nat.mul_le_mul_right base (show u.high+1 ≤ q from ok.2)
  rw [Nat.succ_mul,Nat.mul_comm q] at bound
  refine ⟨(Nat.div_lt_iff_lt_mul qPositive).mpr ?_,Nat.mod_lt _ qPositive,?_⟩
  · unfold join
    have := ok.1.2
    omega
  · exact Nat.div_add_mod' _ _

theorem fullProduct (aa : a < base) (bb : b < base) :
    fits (mul64 a b) ∧ join (mul64 a b) = a*b :=
  ⟨fitsSplit (Nat.mul_lt_mul_of_lt_of_le aa (Nat.le_of_lt bb) positive),joined _⟩

theorem fullSum (aa : a < base) (bb : b < base) :
    fits (add64 a b) ∧ join (add64 a b) = a+b ∧ (add64 a b).high ≤ 1 := by
  unfold add64
  refine ⟨fitsSplit ?_,joined _,?_⟩
  · have two : 2*base ≤ storage := by decide
    omega
  · apply Nat.le_of_lt_succ
    show (a+b)/base < 2
    rw [Nat.div_lt_iff_lt_mul positive]
    omega

end Ghost.PIR

#print axioms Ghost.PIR.constants
#print axioms Ghost.PIR.sizes
#print axioms Ghost.PIR.positive
#print axioms Ghost.PIR.qPositive
#print axioms Ghost.PIR.qFits
#print axioms Ghost.PIR.responseFits
#print axioms Ghost.PIR.joined
#print axioms Ghost.PIR.pairBound
#print axioms Ghost.PIR.fitsSplit
#print axioms Ghost.PIR.recoverPair
#print axioms Ghost.PIR.determines
#print axioms Ghost.PIR.division
#print axioms Ghost.PIR.fullProduct
#print axioms Ghost.PIR.fullSum
