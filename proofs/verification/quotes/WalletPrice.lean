import Reuse

namespace Ghost.Quote

open Ghost.Bundle

inductive Kind where
  | coin
  | data
  deriving DecidableEq

def units : Kind → Nat
  | .coin => firstGas
  | .data => 26333252

def limit : Kind → Nat
  | .coin => 2^96-1
  | .data => 250000000000000000

def legal (kind : Kind) (paid : Nat) := 1 ≤ paid ∧ paid ≤ limit kind

def native (kind : Kind) (refs : Nat → Nat) (h paid beta : Nat) : Bool :=
  let gas := units kind
  let now := charge (refs (start h)) gas
  if now ≥ 2^128 ∨ paid < 1 ∨ limit kind < paid then false
  else if paid = now then decide (beta ≤ now/gas)
  else if start h < 4 then false
  else
    let prior := charge (refs (previous h)) gas
    decide (prior < 2^128 ∧ paid = prior ∧ beta ≤ prior/gas)

variable {kind : Kind} {refs : Nat → Nat} {h paid beta ref : Nat}

theorem classBounds (kind : Kind) : 0 < units kind ∧ units kind ≤ 30000000 ∧
    limit kind < 2^96 := by
  cases kind <;> decide

theorem positivePrice (kind : Kind) (ref : Nat) :
    0 < charge ref (units kind) := by
  have x := Nat.mul_pos (classBounds kind).1 (Nat.lt_of_le_of_lt (Nat.zero_le _) (priceUp ref))
  unfold charge basePart
  omega

theorem safeQuote (kind : Kind) (small : ref < 2^96) :
    price ref < 2^128 ∧ basePart ref (units kind) < 2^128 ∧
      charge ref (units kind) < 2^128 := by
  have upper : price ref ≤ 2^97 := by unfold price; omega
  have mul : basePart ref (units kind) ≤ 30000000*2^97 :=
    Nat.mul_le_mul (classBounds kind).2.1 upper
  have tip := nominalExact (basePart ref (units kind))
  unfold charge
  omega

theorem exactNative (kind : Kind) (refs : Nat → Nat) (h paid beta : Nat) :
    native kind refs h paid beta = true ↔
    charge (refs (start h)) (units kind) < 2^128 ∧ legal kind paid ∧
    accepted refs h (units kind) paid beta := by
  unfold native legal accepted matchesPrice
  simp only [computed]
  have cap := (classBounds kind).2.2
  have offset : (start h < 4 ↔ start h / 4 = 0) := by omega
  split
  · simp only [Bool.false_eq_true,false_iff]
    omega
  · split
    · rename_i hit
      rw [decide_eq_true_iff,hit]
      omega
    · split
      · simp only [Bool.false_eq_true,false_iff]
        omega
      · rw [decide_eq_true_iff]
        constructor
        · rintro ⟨_,paidFor,cover⟩
          rw [←paidFor] at cover
          omega
        · rintro ⟨_,_,cover,now | prior⟩
          · contradiction
          · rw [←prior.2]
            exact ⟨by omega,rfl,cover⟩

theorem nativeNode (kind : Kind) (fits : refs (start h) < 2^96) :
    native kind refs h paid beta = true ↔
      legal kind paid ∧ nodeAccepts refs h (units kind) paid beta := by
  rw [exactNative]
  have safe := (safeQuote kind fits).2.2
  have current : charge (refs (windowStart h)) (units kind) < modulus := by
    rw [←first]
    unfold modulus
    omega
  have gas := (classBounds kind).1
  constructor
  · rintro ⟨_,ok,chosen⟩
    have small := (classBounds kind).2.2
    have paidFits : paid < modulus := by unfold legal at ok; unfold modulus; omega
    exact ⟨ok,nodeOfAccepted gas current paidFits chosen⟩
  · rintro ⟨ok,chosen⟩
    exact ⟨safe,ok,acceptedOfNode gas chosen⟩

theorem dataReserve {paid : Nat} (ok : native .data refs h paid beta = true) :
    paid ≤ 250000000000000000 ∧ 26333252*beta ≤ paid := by
  obtain ⟨_,allowed,enough,_⟩ := (exactNative ..).mp ok
  exact ⟨allowed.2,(inclusionCover (classBounds .data).1).mp enough⟩

theorem coinFields (ok : native .coin refs h paid beta = true) :
    paid < 2^96 ∧ 26614792*beta ≤ paid := by
  obtain ⟨_,allowed,enough,_⟩ := (exactNative ..).mp ok
  exact ⟨Nat.lt_of_le_of_lt allowed.2 (classBounds .coin).2.2,
    (inclusionCover (classBounds .coin).1).mp enough⟩

end Ghost.Quote

#print axioms Ghost.Quote.classBounds
#print axioms Ghost.Quote.positivePrice
#print axioms Ghost.Quote.safeQuote
#print axioms Ghost.Quote.exactNative
#print axioms Ghost.Quote.nativeNode
#print axioms Ghost.Quote.dataReserve
#print axioms Ghost.Quote.coinFields
