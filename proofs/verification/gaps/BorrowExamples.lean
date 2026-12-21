import SignedDigit
import UniqueNeighbor
import BorrowRows

namespace Ghost.Borrow
open Opening

def mask (f : Word) : Nat → Nat
  | 0 => 0
  | i+1 => mask f i * 2 + f i

def recorded (r : Sample) : Bool :=
  let a := word r.1
  let b := word r.2.1
  amount (differences a b) == r.2.2.1 && mask (flags a b) 32 == r.2.2.2

theorem realGap : ∃ w, Accept (word 9) (word 10) (word 11) w := by
  apply (exactInterval (represent _) (represent _) (represent _)).mpr
  unfold Gap
  decide +kernel

theorem realEnd : ∃ w, Accept (word 9) (word (2^256-1)) (word 0) w := by
  apply (exactInterval (represent _) (represent _) (represent _)).mpr
  unfold Gap
  decide +kernel

theorem rejectEqual : ¬∃ w, Accept (word 9) (word 11) (word 11) w := by
  rw [exactInterval (represent _) (represent _) (represent _)]
  unfold Gap
  decide +kernel

theorem vectors0 : recorded sample0 = true ∧
    recorded sample1 = true ∧
    recorded sample2 = true ∧
    recorded sample3 = true := by decide +kernel

theorem vectors1 : recorded sample4 = true ∧
    recorded sample5 = true ∧
    recorded sample6 = true ∧
    recorded sample7 = true := by decide +kernel

theorem vectors2 : recorded sample8 = true ∧
    recorded sample9 = true ∧
    recorded sample10 = true ∧
    recorded sample11 = true := by decide +kernel

theorem vectors3 : recorded sample12 = true ∧
    recorded sample13 = true ∧
    recorded sample14 = true ∧
    recorded sample15 = true := by decide +kernel

theorem vectors4 : recorded sample16 = true ∧
    recorded sample17 = true ∧
    recorded sample18 = true ∧
    recorded sample19 = true := by decide +kernel

theorem vectors5 : recorded sample20 = true ∧
    recorded sample21 = true ∧
    recorded sample22 = true ∧
    recorded sample23 = true := by decide +kernel

theorem vectors6 : recorded sample24 = true ∧
    recorded sample25 = true ∧
    recorded sample26 = true ∧
    recorded sample27 = true := by decide +kernel

theorem vectors7 : recorded sample28 = true ∧
    recorded sample29 = true ∧
    recorded sample30 = true ∧
    recorded sample31 = true := by decide +kernel

theorem vectors8 : recorded sample32 = true ∧
    recorded sample33 = true ∧
    recorded sample34 = true ∧
    recorded sample35 = true := by decide +kernel

theorem vectors9 : recorded sample36 = true ∧
    recorded sample37 = true ∧
    recorded sample38 = true ∧
    recorded sample39 = true := by decide +kernel

theorem vectors10 : recorded sample40 = true ∧
    recorded sample41 = true ∧
    recorded sample42 = true ∧
    recorded sample43 = true := by decide +kernel

end Ghost.Borrow

#print axioms Ghost.Borrow.realGap
#print axioms Ghost.Borrow.realEnd
#print axioms Ghost.Borrow.rejectEqual
#print axioms Ghost.Borrow.vectors0
#print axioms Ghost.Borrow.vectors1
#print axioms Ghost.Borrow.vectors2
#print axioms Ghost.Borrow.vectors3
#print axioms Ghost.Borrow.vectors4
#print axioms Ghost.Borrow.vectors5
#print axioms Ghost.Borrow.vectors6
#print axioms Ghost.Borrow.vectors7
#print axioms Ghost.Borrow.vectors8
#print axioms Ghost.Borrow.vectors9
#print axioms Ghost.Borrow.vectors10
