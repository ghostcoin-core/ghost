import PayChecks

namespace Ghost.CoinAdmission

theorem prependAppend (n x : Nat) (left right : Bytes) :
    prepend n x (left ++ right) = prepend n x left ++ right := by
  induction n generalizing x left with
  | zero => rfl
  | succ n ih => exact ih (x/256) (x.toUInt8::left)

theorem packStep (n x : Nat) :
    pack (n+1) x = pack n (x/256) ++ [x.toUInt8] :=
  prependAppend n (x/256) [] [x.toUInt8]

theorem packedSize (n x : Nat) : (pack n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [packStep,ih]

theorem readPacked {n x : Nat} (fits : x < 256^n) : value (pack n x) = x := by
  induction n generalizing x with
  | zero =>
    rw [Nat.pow_zero] at fits
    have x0 : x = 0 := by omega
    rw [x0]; rfl
  | succ n ih =>
    have smaller : x/256 < 256^n := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 256)]
      rwa [Nat.pow_succ] at fits
    have prior := ih smaller
    unfold value at *
    simp only [packStep,List.foldl_append,List.foldl_cons,List.foldl_nil,prior]
    change (x/256)*256 + x % 256 = x
    omega

theorem injective {n x y : Nat} (a : x < 256^n) (b : y < 256^n) :
    pack n x = pack n y ↔ x = y := by
  constructor
  · intro same
    rw [← readPacked a,← readPacked b,same]
  · exact congrArg (pack n)

theorem zeroWord (n : Nat) : pack n 0 = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [packStep,show 0 / 256 = 0 by rfl,ih]
    exact (List.replicate_succ' ..).symm

theorem reservedIff {n x : Nat} (fits : x < 256^n) :
    pack n x = List.replicate n 0 ↔ x = 0 := by
  rw [← zeroWord]
  exact injective fits (Nat.lt_of_le_of_lt (Nat.zero_le _) fits)

def amount (x : Nat) : RevealEncoding.Amount := ⟨pack 16 x,packedSize _ _⟩
def field (x : Nat) := RevealEncoding.feeWord (amount x)

theorem initialZero (n : Nat) (xs : Bytes) : value (List.replicate n 0 ++ xs) = value xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact ih

theorem fieldValue {x : Nat} (fits : x ≤ limit) :
    (field x).length = 32 ∧ value (field x) = x ∧ x < 2^128 := by
  have bound : limit < 2^128 := by decide
  have size := Nat.lt_of_le_of_lt fits bound
  exact ⟨by simp [field,RevealEncoding.feeWord,amount,packedSize],
    (initialZero 16 (pack 16 x)).trans (readPacked (n := 16) size),size⟩

theorem constructorIff (x : Nat) : checkedAmount x = some x ↔ x < 2^96 := by
  simp [checkedAmount,limit]; omega

-- A 96-bit amount is below the native u128 range. The subtraction sites
-- run in u128, and the successor calculation runs in u64.
theorem checkedDifference {a b : Nat} (h : b ≤ a) (bound : a ≤ limit) :
    (checkedSub a b).bind checkedAmount = some (a-b) := by
  have ok := Nat.le_trans (Nat.sub_le a b) bound
  simp [checkedSub,h,checkedAmount,Nat.not_lt.mpr ok]

#print axioms prependAppend
#print axioms packStep
#print axioms packedSize
#print axioms readPacked
#print axioms injective
#print axioms zeroWord
#print axioms reservedIff
#print axioms initialZero
#print axioms fieldValue
#print axioms constructorIff
#print axioms checkedDifference

end Ghost.CoinAdmission
