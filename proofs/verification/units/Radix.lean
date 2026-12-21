import Std

namespace Ghost.Units

-- Fixed width, most significant digit first. The low digit is written
-- last, using the same quotient and remainder for both decimal and bytes.
def encode (base : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | width+1,n => encode base width (n / base) ++ [n % base]

def value (base : Nat) : List Nat → Nat
  | [] => 0
  | d::ds => d * base ^ ds.length + value base ds

def Valid (base : Nat) (xs : List Nat) := ∀ d ∈ xs, d < base

instance (b : Nat) (ds : List Nat) : Decidable (Valid b ds) := by
  unfold Valid
  infer_instance

variable {base width n : Nat} {xs ys : List Nat}

theorem encodedLength (b w v : Nat) : (encode b w v).length = w := by
  induction w generalizing v <;> simp_all [encode]

theorem encodedDigits (pos : 0 < base) (w v : Nat) : Valid base (encode base w v) := by
  induction w generalizing v with
  | zero => simp [encode,Valid]
  | succ w ih =>
    intro d member
    simp only [encode,List.mem_append,List.mem_singleton] at member
    rcases member with head | last
    · exact ih _ d head
    · rw [last]; exact Nat.mod_lt _ pos

theorem zeroDigits (base width : Nat) :
    encode base width 0 = List.replicate width 0 := by
  induction width with
  | zero => rfl
  | succ w ih =>
    simp only [encode,Nat.zero_div,Nat.zero_mod,ih]
    rw [List.replicate_succ']

theorem accumulate (base start : Nat) (xs : List Nat) :
    xs.foldl (fun acc d => acc*base+d) start =
      start * base^xs.length + value base xs := by
  induction xs generalizing start with
  | nil => simp [value]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.length_cons,value,Nat.pow_succ',Nat.add_mul]
    rw [Nat.mul_assoc,Nat.add_assoc]

theorem concatenate (base : Nat) (xs ys : List Nat) :
    value base (xs++ys) = value base xs * base^ys.length + value base ys := by
  have h := accumulate base 0 (xs++ys)
  rw [List.foldl_append,accumulate,accumulate] at h
  simpa using h.symm

theorem smallValue (ok : Valid base xs) :
    value base xs < base ^ xs.length := by
  induction xs with
  | nil => simp [value]
  | cons d ds ih =>
    have digit := ok d (by simp)
    have rest := ih (fun i mem => ok i (by simp [mem]))
    have step := Nat.mul_le_mul_right (base^ds.length) (Nat.succ_le_of_lt digit)
    rw [Nat.succ_mul] at step
    rw [List.length_cons,Nat.pow_succ',value]
    omega

theorem exactWidth (pos : 0 < base) (fits : n < base^width) :
    value base (encode base width n) = n := by
  induction width generalizing n with
  | zero =>
    rw [Nat.pow_zero] at fits
    simp [value,encode,show n = 0 by omega]
  | succ w ih =>
    rw [Nat.pow_succ] at fits
    have reduced := (Nat.div_lt_iff_lt_mul pos).2 fits
    rw [encode,concatenate,ih reduced]
    simp only [List.length_singleton,Nat.pow_one,value,List.length_nil,Nat.pow_zero,
      Nat.mul_one,Nat.add_zero]
    exact Nat.div_add_mod' _ _

theorem injectiveWord (pos : 0 < base) (a b : Nat)
    (fitsA : a < base^width) (fitsB : b < base^width)
    (eq : encode base width a = encode base width b) : a = b := by
  have h := congrArg (value base) eq
  rwa [exactWidth pos fitsA,exactWidth pos fitsB] at h

theorem extend (pos : 0 < base) (fits : n < base^width) (extra : Nat) :
    encode base (extra+width) n =
      List.replicate extra 0 ++ encode base width n := by
  induction width generalizing n with
  | zero =>
    rw [Nat.pow_zero] at fits
    rw [show n = 0 by omega,Nat.add_zero,zeroDigits,encode,List.append_nil]
  | succ w ih =>
    rw [Nat.pow_succ] at fits
    have reduced := (Nat.div_lt_iff_lt_mul pos).2 fits
    rw [Nat.add_succ]
    simp only [encode,ih reduced,List.append_assoc]

end Ghost.Units

#print axioms Ghost.Units.encodedLength
#print axioms Ghost.Units.encodedDigits
#print axioms Ghost.Units.zeroDigits
#print axioms Ghost.Units.accumulate
#print axioms Ghost.Units.concatenate
#print axioms Ghost.Units.smallValue
#print axioms Ghost.Units.exactWidth
#print axioms Ghost.Units.injectiveWord
#print axioms Ghost.Units.extend
