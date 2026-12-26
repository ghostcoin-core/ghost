import MemRows
import MemCost

namespace Ghost.VMMemory

def allowed (a : Args) : Tariff → Bool
  | .init i _ => decide (a i ≤ maxInit)
  | _ => true

def additional (a : Args) (c : Context) : Tariff → Nat
  | .plain => 0
  | .perWord i rate ext => words (a i) * rate + if ext && !c.warm then coldCost else 0
  | .events i n => logBase + n*logTopic + a i*logData
  | .init i rate => rate * words (a i)
  | .invoke value create => callExtras a c value create

theorem smallCall (a : Args) (c : Context) (value create : Bool) :
    callExtras a c value create ≤ 34000 := by
  unfold callExtras transferCost accountCost
  split
  · split <;> omega
  · omega

theorem smallPerWord {s : Shape} {a : Args} {i rate : Nat} (small : need a s ≤ cap)
    (part : i ∈ sizes s) (cost : rate ≤ 8) :
    a i < modulus ∧ words (a i)*rate ≤ 34359738360 := by
  have fit := Nat.le_trans (sizeLe a s i part) small
  exact ⟨Nat.lt_of_le_of_lt fit capFit.1,Nat.mul_le_mul (wordBound fit) cost⟩

theorem perWordFee {a : Args} {fee i rate : Nat} (c : Context) (ext : Bool)
    (fits : fee < 2^56) (len : a i < modulus) (cost : words (a i)*rate ≤ 34359738360) :
    dynamicBase a c fee (.perWord i rate ext) =
      some (fee + additional a c (.perWord i rate ext)) := by
  have fit : words (a i)*rate < modulus := by unfold modulus; omega
  have base : fee + words (a i)*rate < modulus := by unfold modulus; omega
  have cold : fee + words (a i)*rate + coldCost < modulus := by unfold modulus coldCost; omega
  simp only [dynamicBase,Nat.not_le_of_gt len,↓reduceIte,wordExact len,mulSome fit,
    Option.bind_eq_bind,Option.bind_some,addSome base,additional]
  split
  · rw [addSome cold,Nat.add_assoc]
  · simp

theorem eventFee {a : Args} {fee i n : Nat} (c : Context)
    (fits : fee < 2^56) (len : a i ≤ cap) (topics : n ≤ 4) :
    dynamicBase a c fee (.events i n) = some (fee + additional a c (.events i n)) := by
  have small := Nat.lt_of_le_of_lt len capFit.1
  have base : fee+logBase < modulus := by unfold modulus logBase; omega
  have feeTopics : n*logTopic < modulus := by unfold logTopic modulus; omega
  have topicSum : fee+logBase+n*logTopic < modulus := by unfold logBase logTopic modulus; omega
  have data : a i*logData < modulus := by unfold logData modulus; unfold cap at len; omega
  have full : fee+logBase+n*logTopic+a i*logData < modulus := by
    unfold logBase logTopic logData modulus
    unfold cap at len
    omega
  simp only [dynamicBase,Nat.not_le_of_gt small,↓reduceIte,Option.bind_eq_bind,Option.bind_some,additional,
    addSome base,lowSmall feeTopics,addSome topicSum,mulSome data,addSome full]
  simp only [Nat.add_assoc]

theorem initFee {a : Args} {fee i rate : Nat} (c : Context)
    (fits : fee < 2^56) (len : a i < modulus) (cost : words (a i)*rate ≤ 34359738360) :
    dynamicBase a c fee (.init i rate) =
      if allowed a (.init i rate) then some (fee + additional a c (.init i rate)) else none := by
  rw [Nat.mul_comm] at cost
  have fit : rate * ((a i+31)/32) < modulus := by unfold words at cost; unfold modulus; omega
  have base : fee + rate * ((a i+31)/32) < modulus := by unfold words at cost; unfold modulus; omega
  by_cases ok : a i ≤ maxInit
  · simp [dynamicBase,allowed,ok,Nat.not_le_of_gt len,Nat.not_lt_of_ge ok,
      additional,words,lowSmall fit,addSome base]
  · simp [dynamicBase,allowed,ok,Nat.lt_of_not_le ok]

theorem dynamicExact {a : Args} {fee : Nat} {s : Shape} {t : Tariff}
    (terms : permitted s t) (c : Context) (small : need a s ≤ cap) (fits : fee < 2^56) :
    dynamicBase a c fee t =
      if allowed a t then some (fee + additional a c t) else none := by
  cases t with
  | plain => rfl
  | perWord i rate ext =>
    simp only [permitted,decide_eq_true_eq] at terms
    obtain ⟨len,cost⟩ := smallPerWord small terms.1 terms.2
    exact perWordFee c ext fits len cost
  | events i n =>
    simp only [permitted,decide_eq_true_eq] at terms
    exact eventFee c fits (Nat.le_trans (sizeLe _ _ _ terms.1) small) terms.2
  | init i rate =>
    simp only [permitted,decide_eq_true_eq] at terms
    obtain ⟨len,cost⟩ := smallPerWord small terms.1 terms.2
    exact initFee c fits len cost
  | invoke transfers creates =>
    have upper := smallCall a c transfers creates
    have fit : callExtras a c transfers creates + fee < modulus := by unfold modulus; omega
    rw [dynamicBase,addSome fit,Nat.add_comm]
    rfl

end Ghost.VMMemory

#print axioms Ghost.VMMemory.smallCall
#print axioms Ghost.VMMemory.smallPerWord
#print axioms Ghost.VMMemory.perWordFee
#print axioms Ghost.VMMemory.eventFee
#print axioms Ghost.VMMemory.initFee
#print axioms Ghost.VMMemory.dynamicExact
