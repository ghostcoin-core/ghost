import ByteCells

namespace Ghost.Amounts

def pub (x : Parts) : Word := fun i =>
  if i < 163 then 0
  else if i < 195 then bytes32 x.pay (i-163)
  else if i < 227 then bytes32 x.fee (i-195)
  else 0

def bitWord (n c : Nat) :=
  atBit (bytes32 n ((c-3105)/8)) ((c-3105)%8)

def grid (x : Parts) : Trace := fun r c =>
  if c < 3105 then 0
  else if c < 3361 then
    if r = 120 then bitWord x.sum c
    else if r = 984 then bitWord x.rest c else 0
  else if c < 3802 then 0
  else if c < 3808 then limb x.sum (c-3802)
  else if c < 3814 then limb x.rest (c-3808)
  else if c < 3824 then
    if (c-3814)%2 = 0 then lowFlag x ((c-3814)/2+1)
    else highFlag x ((c-3814)/2+1)
  else 0

theorem publicByte (x : Parts) (i : Nat) : pub x i < 256 := by
  unfold pub
  repeat' first | split | exact byteBelow _ _ | decide

theorem extractPay (x : Parts) {i : Nat} (hi : i < 32) :
    published (pub x) 163 i = bytes32 x.pay i := by
  simp [published,pub,show ¬163+i < 163 by omega,show 163+i < 195 by omega]

theorem extractFee (x : Parts) {i : Nat} (hi : i < 32) :
    published (pub x) 195 i = bytes32 x.fee i := by
  simp [published,pub,show ¬195+i < 195 by omega,show ¬195+i < 163 by omega,show 195+i < 227 by omega]

theorem fieldSize (x : Parts) (r c : Nat) : grid x r c < modulus := by
  have b (n) : bitWord n c < modulus := Nat.lt_trans (bitBelow _ _) (by decide)
  have l (n i) : limb n i < modulus := Nat.lt_trans (smallLimb _ _) (by decide)
  have a (i) : lowFlag x i < modulus := Nat.lt_trans (firstFlag ..) (by decide)
  have d (i) : highFlag x i < modulus := Nat.lt_trans (nextFlag ..) (by decide)
  unfold grid
  repeat' first | split | apply a | apply b | apply d | apply l | decide

theorem steady (x : Parts) (r c : Nat) (lower : 3802 ≤ c) : grid x (r+1) c = grid x r c := by
  simp only [grid,if_neg (show ¬ c < 3361 by omega)]

theorem bitPosition (v i k : Nat) (hk : k < 8) :
    bitWord v (3105 + 8*i + k) = atBit (bytes32 v i) k := by
  unfold bitWord
  rw [show (3105+8*i+k-3105)/8 = i by omega,show (3105+8*i+k-3105)%8 = k by omega]

theorem selectedRow (x : Parts) (r n : Nat)
    (sel : r = 120 ∧ n = x.sum ∨ r = 984 ∧ n = x.rest)
    (i k : Nat) (hi : i < 32) (hk : k < 8) :
    grid x r (3105 + 8*i + k) = atBit (bytes32 n i) k := by
  rcases sel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [grid,show ¬3105+8*i+k < 3105 by omega,show 3105+8*i+k < 3361 by omega,bitPosition _ _ _ hk]

theorem selectedByte (x : Parts) (r n : Nat)
    (sel : r = 120 ∧ n = x.sum ∨ r = 984 ∧ n = x.rest)
    (i : Nat) (hi : i < 32) : hidden (grid x) r i = bytes32 n i := by
  rw [← reconstructByte (byteBelow n i)]
  unfold hidden octet
  simp only [selectedRow x r n sel i 0 hi (by decide),selectedRow x r n sel i 1 hi (by decide),
    selectedRow x r n sel i 2 hi (by decide),selectedRow x r n sel i 3 hi (by decide),
    selectedRow x r n sel i 4 hi (by decide),selectedRow x r n sel i 5 hi (by decide),
    selectedRow x r n sel i 6 hi (by decide),selectedRow x r n sel i 7 hi (by decide)]

end Ghost.Amounts

#print axioms Ghost.Amounts.publicByte
#print axioms Ghost.Amounts.extractPay
#print axioms Ghost.Amounts.extractFee
#print axioms Ghost.Amounts.fieldSize
#print axioms Ghost.Amounts.steady
#print axioms Ghost.Amounts.bitPosition
#print axioms Ghost.Amounts.selectedRow
#print axioms Ghost.Amounts.selectedByte
