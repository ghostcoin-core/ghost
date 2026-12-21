import SignatureLayout
import LayerEquations

namespace Ghost.Signed
open Layers

abbrev Bytes := List Nat

def bounded (xs : Bytes) := ∀ v ∈ xs, v < 256

def limb (x y : Nat) := (x + 256*y) % characteristic

theorem exactLimb {x y : Nat} (lo : x < 256) (hi : y < 256) :
    limb x y = x + 256*y ∧ limb x y < 65536 := by
  have small : x + 256*y < characteristic := by unfold characteristic; omega
  rw [limb,Nat.mod_eq_of_lt small]
  omega

theorem recover {x y u v : Nat} (a : x < 256) (b : y < 256)
    (c : u < 256) (d : v < 256) (equal : limb x y = limb u v) : x = u ∧ y = v := by
  rw [(exactLimb a b).1,(exactLimb c d).1] at equal
  omega

def atByte (xs : Bytes) (i : Nat) := xs[i]?.getD 0

theorem byte {xs : Bytes} (ok : bounded xs) (i : Nat) : atByte xs i < 256 := by
  by_cases lt : i < xs.length
  · rw [atByte,List.getElem?_eq_getElem lt]
    exact ok _ (List.getElem_mem lt)
  · rw [atByte,List.getElem?_eq_none (by omega)]
    decide

def pair (xs : Bytes) (j k : Nat) :=
  limb (atByte xs (8*j + 2*k)) (atByte xs (8*j + 2*k+1))

def fourLanes (xs tr : Bytes) := ∀ j < 4, ∀ k < 4, pair xs j k = pair tr j k

theorem allKeyBytes {key tr : Bytes} (kb : bounded key) (tb : bounded tr)
    (same : fourLanes key tr) (i : Nat) (small : i < 32) : atByte key i = atByte tr i := by
  let j := i/8
  let k := i%8/2
  have h := same j (by unfold j;omega) k (by unfold k;omega)
  obtain ⟨lo,hi⟩ := recover (byte kb _) (byte kb _) (byte tb _) (byte tb _) h
  have whereAt : i = 8*j+2*k ∨ i = 8*j+2*k+1 := by unfold j k;omega
  rcases whereAt with a|b
  · exact a.symm ▸ lo
  · exact b.symm ▸ hi

theorem keyPrefix {key tr : Bytes} (kb : bounded key) (tb : bounded tr)
    (len : key.length = 32) (full : tr.length = 64)
    (same : fourLanes key tr) : key = tr.take 32 := by
  apply List.ext_getElem
  · rw [len,List.length_take,full]
    rfl
  intro i hi _
  have h := allKeyBytes kb tb same i (by omega)
  rw [atByte,atByte,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem (by omega)] at h
  rw [List.getElem_take]
  exact h

theorem location (j k : Nat) (lane : j < 4) (inside : k < 4) :
    20 ≤ 20 + 8*j + 2*k ∧ 20 + 8*j + 2*k+1 < 52 := by omega

end Ghost.Signed

#print axioms Ghost.Signed.exactLimb
#print axioms Ghost.Signed.recover
#print axioms Ghost.Signed.byte
#print axioms Ghost.Signed.allKeyBytes
#print axioms Ghost.Signed.keyPrefix
#print axioms Ghost.Signed.location
