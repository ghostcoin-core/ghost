import BitEncoding

namespace Ghost.Bits

-- A base wire is sent as eight extension coefficients after its wire id.
def base (x : Nat) : Row := fun j => if j = 0 then x else 0

structure Link where
  id : Nat
  value : Row

def send (id x en : Nat) : Option Link :=
  if en = 1 then some ⟨id,base x⟩ else none

def input (p v : Row) :=
  send (p 0) (reconstruction v % modulus) (p 63)

def output (p v : Row) (i : Nat) :=
  send (p (1+i)) (v i) (p (32+i))

def live (p : Row) (k : Nat) :=
  p 63 = 1 ∧ k ≤ 31 ∧ ∀ i < 31, p (32+i) = if i < k then 1 else 0

variable {v p : Row} {n k i : Nat}

theorem inputCorrect (active : live p k) (fit : bounded v) (ok : assertions v) :
    input p v = some ⟨p 0,base n⟩ ↔ Represents v n := by
  simp [input,send,active.1,Represents,fit,ok]
  constructor
  · intro h
    simpa [base] using congrFun h 0
  · intro h
    rw [h]

theorem enabled (active : live p k) (ok : Represents v n) (on : i < k) :
    output p v i = some ⟨p (1+i),base ((n >>> i) &&& 1)⟩ := by
  have pos : i < 31 := by have := active.2.1; omega
  simp [output,send,active.2.2 i pos,on,exactWire ok pos]

theorem disabled (active : live p k) (v : Row) (pos : i < 31) (off : k ≤ i) :
    output p v i = none := by
  simp [output,send,active.2.2 i pos,Nat.not_lt_of_ge off]

theorem onlyBase {x : Nat} {id : Nat} {c : Row} {flag : Nat}
    (someValue : send id x flag = some ⟨id,c⟩) :
    flag = 1 ∧ c 0 = x ∧ ∀ j, 0 < j → c j = 0 := by
  unfold send at someValue
  split at someValue
  · simp only [Option.some.injEq,Link.mk.injEq,true_and] at someValue
    subst c
    exact ⟨by assumption,rfl,by intro j pos; simp [base,Nat.ne_of_gt pos]⟩
  · contradiction

theorem noTraffic (padding : ∀ j < 64, p j = 0) (v : Row) :
    input p v = none ∧ ∀ i < 31, output p v i = none := by
  constructor
  · simp [input,send,padding 63 (by decide)]
  · intro i lt
    simp [output,send,padding (32+i) (by omega)]

theorem fromMessage (active : live p k) (fit : bounded v) (ok : assertions v)
    (message : input p v = some ⟨p 0,base n⟩) :
    n < modulus ∧ partialValue v k = n % 2^k ∧
    (∀ i < k, output p v i = some ⟨p (1+i),base (digit n i)⟩) ∧
    (∀ i < 31, k ≤ i → output p v i = none) := by
  have row := (inputCorrect active fit ok).mp message
  refine ⟨(exactReconstruction row).2,exactLow row active.2.1,?_,fun _ lt ge => disabled active _ lt ge⟩
  intro i lt
  rw [enabled active row lt,shiftMask]

end Ghost.Bits

#print axioms Ghost.Bits.inputCorrect
#print axioms Ghost.Bits.enabled
#print axioms Ghost.Bits.disabled
#print axioms Ghost.Bits.onlyBase
#print axioms Ghost.Bits.noTraffic
#print axioms Ghost.Bits.fromMessage
