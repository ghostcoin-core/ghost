import VMGate

namespace Ghost.VMStack

def operand (code : List UInt8) (pc n : Nat) := (code.drop (pc+1)).take n

def appendByte (v : Nat) (b : UInt8) := v * 256 + b.toNat
def numeric (bs : List UInt8) := bs.foldl appendByte 0

theorem fetch (code : List UInt8) (pc : Nat) (inside : pc < code.length) :
    getOp code pc = code[pc].toNat := by simp [getOp,inside]

theorem outsideStop (code : List UInt8) (pc : Nat) (endOfCode : code.length ≤ pc) :
    getOp code pc = 0 := by simp [getOp,Nat.not_lt_of_ge endOfCode]

theorem byteFetched (code : List UInt8) (pc : Nat) : getOp code pc < 256 := by
  by_cases ok : pc < code.length
  · rw [fetch code pc ok]
    exact UInt8.toNat_lt _
  · rw [outsideStop code pc (by omega)]
    decide

theorem dropMin (bs : List UInt8) (n : Nat) : bs.drop (min bs.length n) = bs.drop n := by
  by_cases fits : n ≤ bs.length
  · rw [Nat.min_eq_right fits]
  · rw [Nat.min_eq_left (by omega),List.drop_eq_nil_of_le (by omega : bs.length ≤ n)]
    simp

theorem clamp (bs : List UInt8) (i n : Nat) :
    let start := min bs.length i
    let stop := min bs.length (start+n)
    (bs.drop start).take (stop-start) = (bs.drop i).take n := by
  intro start stop
  have value : stop-start = min n (bs.drop i).length := by
    simp only [stop,start,List.length_drop]; omega
  rw [value]
  change (bs.drop (min bs.length i)).take _ = _
  rw [dropMin]
  by_cases fits : n ≤ (bs.drop i).length
  · rw [Nat.min_eq_left fits]
  · rw [Nat.min_eq_right (by omega),List.take_of_length_le (by omega : (bs.drop i).length ≤ n)]
    exact List.take_length

theorem immediateData (code : List UInt8) (pc n : Nat) :
    pushData code pc n = operand code pc n ++ List.replicate (n-(operand code pc n).length) 0 := by
  unfold pushData
  split
  next z => simp [z,operand]
  next =>
    split
    next one =>
      subst n
      by_cases low : pc+1 < code.length
      · unfold operand
        rw [List.drop_eq_getElem_cons low,List.getElem?_eq_getElem low]
        rfl
      · have past := Nat.le_of_not_lt low
        simp [operand,List.drop_eq_nil_of_le past,List.getElem?_eq_none past]
    next =>
      simp only [operand,clamp]

theorem pushWidth (code : List UInt8) (pc n : Nat) :
    (pushData code pc n).length = n := by
  simp only [immediateData,List.length_append,List.length_replicate,operand,List.length_take]
  omega

theorem truncated (code : List UInt8) (pc n : Nat) (endOfCode : code.length ≤ pc+1) :
    pushData code pc n = List.replicate n 0 := by
  simp [immediateData,operand,List.drop_eq_nil_of_le endOfCode]

theorem appendZeroes (n value : Nat) :
    (List.replicate n (0 : UInt8)).foldl appendByte value = value * 256^n := by
  induction n generalizing value with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons,ih,Nat.pow_succ']
    simp [appendByte,Nat.mul_assoc]

theorem pushValue (code : List UInt8) (pc n : Nat) :
    numeric (pushData code pc n) =
      numeric (operand code pc n) * 256^(n - (operand code pc n).length) := by
  rw [immediateData,numeric,List.foldl_append,appendZeroes]
  rfl

theorem byteBound (bs : List UInt8) (v k : Nat) (bound : v < 256^k) :
    bs.foldl appendByte v < 256^(k+bs.length) := by
  induction bs generalizing v k with
  | nil => simpa
  | cons b bs ih =>
    have digit := UInt8.toNat_lt b
    have next : appendByte v b < 256^(k+1) := by
      rw [Nat.pow_succ]
      unfold appendByte
      omega
    rw [List.foldl_cons,List.length_cons,show k+(bs.length+1) = k+1+bs.length by omega]
    exact ih _ _ next

theorem fitsWord (code : List UInt8) (pc n : Nat) (width : n ≤ 32) :
    numeric (pushData code pc n) < 256^32 := by
  have small := byteBound (pushData code pc n) 0 0 (by decide)
  rw [Nat.zero_add,pushWidth] at small
  exact Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) width)

theorem pushExec {r : Row} (checked : Verified r) (low : 95 ≤ r.code) (high : r.code ≤ 127)
    (stack : Data) (code : List UInt8) (pc : Nat) :
    let value := numeric (pushData code pc (r.code-95))
    execute stack value r.accesses = stack ++ [value] ∧ value < 256^32 := by
  intro value
  rw [(pushRange checked low high).2]
  exact ⟨rfl,fitsWord _ _ _ (by omega)⟩

end Ghost.VMStack

#print axioms Ghost.VMStack.fetch
#print axioms Ghost.VMStack.outsideStop
#print axioms Ghost.VMStack.byteFetched
#print axioms Ghost.VMStack.dropMin
#print axioms Ghost.VMStack.clamp
#print axioms Ghost.VMStack.immediateData
#print axioms Ghost.VMStack.pushWidth
#print axioms Ghost.VMStack.truncated
#print axioms Ghost.VMStack.appendZeroes
#print axioms Ghost.VMStack.pushValue
#print axioms Ghost.VMStack.byteBound
#print axioms Ghost.VMStack.fitsWord
#print axioms Ghost.VMStack.pushExec
