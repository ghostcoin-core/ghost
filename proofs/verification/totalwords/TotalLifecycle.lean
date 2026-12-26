import TotalFeeHistory
import TotalReplay
import TotalBackstop

namespace Ghost.TotalWords

open Ghost.Escrow (Slot Request)
open Ghost.CodeProofs.Go

def exampleAccount : Store := some (write {empty with nonce := 1} (slot totalIn) (bytes32 (words 100)))
def exampleSlot : Slot := ⟨2^152,false,0,0,60,1,2,0,0,0,0,4,5,6,7⟩
def operations : List Request :=
  [.pay 13, .recommit 17, .debit 0 30 0, .debit 1 30 11, .close]

def exampleOps (rs : List Request) :=
  revealPolicy (words 60) (words 7) ++ routed (Escrow.initial exampleSlot) rs

def exampleEnd (rs : List Request) : Store :=
  (execute exampleAccount (exampleOps rs)).getD none

def exampleFields : GoEscrowSlot := ⟨false,2,0,60,13,17,11,19⟩

theorem operationsValid :
    guards (Escrow.initial exampleSlot) operations := by
  simp [guards, operations, current, Escrow.step, Escrow.settle, Escrow.move, Escrow.initial,
    exampleSlot]

theorem exampleExecuted :
    execute exampleAccount (exampleOps operations) = some (exampleEnd operations) := by
  have ok : (execute exampleAccount (exampleOps operations)).isSome = true := by decide
  unfold exampleEnd
  cases h : execute exampleAccount (exampleOps operations) with
  | none => simp [h] at ok
  | some x => rfl

theorem examplePolicy :
    PolicyHistory exampleAccount (exampleEnd operations) exampleSlot operations exampleFields
      (wire (bytes32 (words 60))) (wire (bytes32 (words 7))) (words 60) (words 7) := by
  refine ⟨by decide,by decide,?_,?_,by decide,?_,operationsValid,?_,exampleExecuted⟩
  · apply (policyGate _ _ _ (by decide) (by decide)).mpr
    decide
  · simp [Escrow.Fits,exampleSlot]
  · exact (slotStart exampleSlot).mpr (by decide)
  · rfl

def exampleRow (rs : List Request) :=
  let s := rs.foldl Escrow.step (Escrow.initial exampleSlot)
  let a := exampleEnd rs
  (fields s,book a,((hidden a).map value).getD limit,s.paid,Escrow.encode s)

theorem lifecycleCount : policyRows.length = 6 := by decide

theorem lifecycleReplay :
    (List.range 6).map (fun i => exampleRow (operations.take i)) = policyRows := by decide

theorem exampleClosed :
    (book (exampleEnd operations) = ⟨117,67,0⟩ ∧
      (hidden (exampleEnd operations)).map value = some 50) := by decide

#print axioms operationsValid
#print axioms exampleExecuted
#print axioms examplePolicy
#print axioms lifecycleCount
#print axioms lifecycleReplay
#print axioms exampleClosed

end Ghost.TotalWords
