import Clocks

namespace Ghost.Guard

def payMessage (w : World) : Message :=
  ⟨false, 96, 0, 0, 100, 0, 0,
   .word 68 (remaining w) :: .word 36 (instr w) :: .word 4 (w.data 4) ::
   .word 0 (callHead 2547310439) :: (observedSlot w).writes⟩

def paid (w : World) : State :=
  ⟨[], (payMessage w).writes, [payMessage w, slotMessage w]⟩

theorem payRequest (w : World) :
    jump w (stacked (observedSlot w) (instr w)) payCall 38 =
    some (bit (decide (bit (w.accept (payMessage w)) = 0)), paid w) := rfl

theorem continueOn {w : World} {s u : State} {b : Block} {v : Nat}
    (branch : jump w s b 38 = some (v, u)) (bs : List Block) (t : State) :
    walk w s (b :: bs) = some t ↔ v = 0 ∧ walk w u bs = some t := by
  by_cases h : v = 0 <;> simp [walk, next, branch, h]

theorem zeroTest (b : Bool) : bit (decide (bit b = 0)) = 0 ↔ b = true := by
  cases b <;> decide

theorem lowTest (x y : Nat) : bit (decide (x < y)) = 0 ↔ y ≤ x := by
  rw [zeroBit]
  simp

theorem addressTest (word : Nat) : shiftRight word 160 = 0 ↔ word < 2^160 := by
  unfold shiftRight
  omega

theorem releasePath (w : World) (t : State) :
    walk w (releaseEntry w) releaseSteps = some t ↔
      w.accept (slotMessage w) = true ∧ height w ≤ deadlineH w ∧ deadlineH w ≤ w.number ∧
      openedAt w ≤ deadlineT w ∧ deadlineT w ≤ w.timestamp ∧
      instr w < 2^160 ∧ w.accept (payMessage w) = true ∧ paid w = t := by
  unfold releaseSteps
  rw [continueOn (slotRequest w), continueOn (overflowHeight w), continueOn (checkHeight w),
      continueOn (overflowTime w), continueOn (checkTime w), continueOn (checkRecipient w),
      continueOn (payRequest w), walk, Option.some.injEq, zeroTest, zeroTest,
      lowTest, lowTest, lowTest, lowTest, addressTest]

end Ghost.Guard

#print axioms Ghost.Guard.payRequest
#print axioms Ghost.Guard.continueOn
#print axioms Ghost.Guard.zeroTest
#print axioms Ghost.Guard.lowTest
#print axioms Ghost.Guard.addressTest
#print axioms Ghost.Guard.releasePath
