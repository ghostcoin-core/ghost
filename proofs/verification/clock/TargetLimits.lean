import Target

namespace Ghost.Clock

def nodeScale (x : Nat) (k : Int) :=
  if k ≥ 0 then x <<< k.toNat
  else if k < -1024 then 0
  else x >>> (-k).toNat

def clientScale (x : Nat) (k : Int) :=
  if k ≥ 0 then x <<< k.toNat
  else x >>> min (-k).toNat 512

def nodeTarget (p : Profile) (e : Int) :=
  if shifts e ≥ 256 then ceiling
  else clip (nodeScale (product p e) (shifts e - 16))

def clientTarget (p : Profile) (e : Int) :=
  if shifts e ≥ 256 then ceiling
  else
    let y := clientScale (product p e) (shifts e - 16) % 2^512
    if y < 2^256 ∧ y ≤ ceiling then max y 1 else ceiling

set_option exponentiation.threshold 512 in
theorem clampShift {x : Nat} (width : x < 2^273) (k : Int) :
    nodeScale x k = scale x k ∧ clientScale x k = scale x k := by
  by_cases pos : 0 ≤ k
  · simp only [nodeScale,clientScale,shifted,if_pos pos,and_self]
  by_cases short : (-k).toNat ≤ 512
  · have ok : ¬k < -1024 := by omega
    simp only [nodeScale,clientScale,shifted,if_neg pos,if_neg ok,Nat.min_eq_left short,
      and_self]
  have big : k ≤ -(273 : Int) := by omega
  have zero := zeros width big (by omega)
  rw [nodeScale,if_neg pos,clientScale,if_neg pos,zero,Nat.min_eq_right (by omega)]
  constructor
  · split
    · rfl
    · simpa only [shifted,if_neg pos] using zero
  · rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_trans width (Nat.pow_lt_pow_right (by decide) (by decide)))

theorem upperClamp (p : Profile) {e : Int} (large : shifts e ≥ 256) :
    target p e = ceiling := by
  have high := changeShift (product p e) (show 240 ≤ shifts e - 16 by omega)
  have base := amountOrder (productRange p e).1 240
  have exactBase : scale radix 240 = 2^256 := by decide
  have h := constants p
  unfold target clip magnitude
  omega

theorem exactNodeTarget (p : Profile) (e : Int) : nodeTarget p e = target p e := by
  unfold nodeTarget
  split
  · exact (upperClamp p (by assumption)).symm
  · rw [(clampShift (productRange p e).2 _).1]
    rfl

theorem exactNarrow (y : Nat) :
    (if y < 2^256 ∧ y ≤ ceiling then max y 1 else ceiling) = clip y := by
  have h := constants .fast
  unfold clip
  split <;> omega

set_option exponentiation.threshold 512 in
theorem clientLane (p : Profile) {e : Int} (bound : shifts e < 256) :
    clientScale (product p e) (shifts e - 16) < 2^512 := by
  rw [(clampShift (productRange p e).2 _).2]
  exact fitsLane (productRange p e).2 (by omega)

set_option exponentiation.threshold 512 in
theorem exactClientTarget (p : Profile) (e : Int) : clientTarget p e = target p e := by
  unfold clientTarget
  split
  · exact (upperClamp p (by assumption)).symm
  · have small := clientLane p (show shifts e < 256 by omega)
    dsimp only
    rw [Nat.mod_eq_of_lt small,exactNarrow,(clampShift (productRange p e).2 _).2]
    rfl

theorem targetAgreement (p : Profile) (e : Int) : nodeTarget p e = clientTarget p e :=
  (exactNodeTarget p e).trans (exactClientTarget p e).symm

end Ghost.Clock

#print axioms Ghost.Clock.clampShift
#print axioms Ghost.Clock.upperClamp
#print axioms Ghost.Clock.exactNodeTarget
#print axioms Ghost.Clock.exactNarrow
#print axioms Ghost.Clock.clientLane
#print axioms Ghost.Clock.exactClientTarget
#print axioms Ghost.Clock.targetAgreement
