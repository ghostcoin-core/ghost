import ByteSubtract

namespace Ghost.Borrow
open Opening

/-- The two difference vectors, both sets of borrow bits, and the
    last-entry flag. No authentication or hash claim is made here. -/
structure Aux where
  left : Word
  right : Word
  lower : Word
  upper : Word
  last : Nat

structure Accept (lo m hi : Word) (w : Aux) : Prop where
  below : Difference lo m w.left w.lower
  above : Difference m hi w.right w.upper
  first : w.lower 0 % modulus = 1
  flag : w.last < modulus ∧ bit w.last
  sum : (w.last * byteSum hi 32) % modulus = 0
  endTest : ((1 + modulus - w.last) * (1 + modulus - w.upper 0)) % modulus = 0

def encode (lo m hi : Word) : Aux :=
  ⟨differences lo m,differences m hi,flags lo m,flags m hi,if amount hi = 0 then 1 else 0⟩

theorem zeroBytes {v : Word} {n : Nat} (h : readBE v n = 0) : byteSum v n = 0 := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [readBE] at h
    rw [byteSum,ih (by omega)]
    omega

theorem checked {lo m hi w} (h : Accept lo m hi w) : Gap (amount lo) (amount m) (amount hi) :=
  between h.below h.above h.first h.flag h.sum h.endTest

theorem flagExact {lo m hi w} (h : Accept lo m hi w) :
    w.last = 1 ↔ amount hi = 0 := by
  have sum := h.sum
  constructor
  · intro one
    rw [one,Nat.one_mul] at sum
    exact zeroSum h.above.right sum
  · intro zero
    have last := h.endTest
    rcases binary h.flag.1 h.flag.2 with off|on
    · have no : w.upper 0 ≠ 1 := fun e => by have := strictBorrow h.above e; omega
      have small := h.above.bits 0 (by decide)
      have b := (binary small.1 small.2).resolve_right no
      rw [off,b] at last
      exact False.elim ((by decide : ((1+modulus-0)*(1+modulus-0)) % modulus ≠ 0) last)
    exact on

theorem realize {lo m hi} (a : Bytes32 lo) (b : Bytes32 m) (c : Bytes32 hi)
    (gap : Gap (amount lo) (amount m) (amount hi)) : Accept lo m hi (encode lo m hi) := by
  have low := constructed a b
  have high := constructed b c
  unfold encode
  refine ⟨low,high,?_,?_,?_,?_⟩ <;> simp only
  · rw [(borrowIff low).mpr gap.1]
    rfl
  · apply canonicalBit
    split <;> simp
  · split
    next hz => rw [zeroBytes (n := 32) hz,Nat.mul_zero]; rfl
    next => rw [Nat.zero_mul]; rfl
  · split
    next =>
      rw [Nat.add_sub_cancel_left,Nat.mul_mod_right]
    next nz =>
      have order := gap.2.resolve_right nz
      rw [(borrowIff high).mpr order,Nat.add_sub_cancel_left,Nat.mul_mod_left]

theorem exactInterval {lo m hi} (a : Bytes32 lo) (b : Bytes32 m) (c : Bytes32 hi) :
    (∃ w, Accept lo m hi w) ↔ Gap (amount lo) (amount m) (amount hi) :=
  ⟨fun ⟨_,h⟩ => checked h,fun g => ⟨_,realize a b c g⟩⟩

def agrees (v w : Aux) :=
  v.last = w.last ∧ ∀ i < 32, v.left i = w.left i ∧ v.right i = w.right i ∧
    v.lower i = w.lower i ∧ v.upper i = w.upper i

theorem forcedWitness {lo m hi w} (h : Accept lo m hi w) : agrees w (encode lo m hi) := by
  refine ⟨?_,fun i lt => ⟨uniqueDigit h.below i lt,uniqueDigit h.above i lt,
    uniqueFlag h.below i lt,uniqueFlag h.above i lt⟩⟩
  unfold encode
  simp only
  split
  next last => exact (flagExact h).mpr last
  next positive => exact (binary h.flag.1 h.flag.2).resolve_right (mt (flagExact h).mp positive)

theorem unique {lo m hi a b} (h : Accept lo m hi a) (g : Accept lo m hi b) : agrees a b := by
  obtain ⟨same,left⟩ := forcedWitness h
  obtain ⟨sameB,right⟩ := forcedWitness g
  refine ⟨same.trans sameB.symm,?_⟩
  intro i lt
  obtain ⟨p,q,r,s⟩ := left i lt
  obtain ⟨u,v,w,z⟩ := right i lt
  exact ⟨p.trans u.symm,q.trans v.symm,r.trans w.symm,s.trans z.symm⟩

end Ghost.Borrow

#print axioms Ghost.Borrow.zeroBytes
#print axioms Ghost.Borrow.checked
#print axioms Ghost.Borrow.flagExact
#print axioms Ghost.Borrow.realize
#print axioms Ghost.Borrow.exactInterval
#print axioms Ghost.Borrow.forcedWitness
#print axioms Ghost.Borrow.unique
