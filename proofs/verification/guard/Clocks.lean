import Dispatch

namespace Ghost.Guard

def callHead (sel : Nat) := shiftLeft sel 224

def slotMessage (w : World) : Message :=
  ⟨true, 96, 0, 0, 36, 256, 480,
   [.word 4 (w.data 4), .word 0 (callHead 3030820362)]⟩

def observedSlot (w : World) : State :=
  ⟨[], .reply 256 480 :: (slotMessage w).writes, [slotMessage w]⟩

def height (w : World) := w.response 256 5
def openedAt (w : World) := w.response 256 6
def remaining (w : World) := w.response 256 3
def instr (w : World) := w.response 256 14

def deadlineH (w : World) := (8640 + height w) % wrap
def deadlineT (w : World) := (259200 + openedAt w) % wrap

def stacked (s : State) (v : Nat) := {s with stack := v :: s.stack}

theorem slotRequest (w : World) :
    jump w (releaseEntry w) slotQuery 38 =
    some (bit (decide (bit (w.accept (slotMessage w)) = 0)), observedSlot w) := rfl

theorem overflowHeight (w : World) :
    jump w (observedSlot w) addHeight 38 =
    some (bit (decide (deadlineH w < height w)), stacked (observedSlot w) (deadlineH w)) := rfl

theorem checkHeight (w : World) :
    jump w (stacked (observedSlot w) (deadlineH w)) heightGate 38 =
    some (bit (decide (w.number < deadlineH w)), observedSlot w) := rfl

theorem overflowTime (w : World) :
    jump w (observedSlot w) addTime 38 =
    some (bit (decide (deadlineT w < openedAt w)), stacked (observedSlot w) (deadlineT w)) := rfl

theorem checkTime (w : World) :
    jump w (stacked (observedSlot w) (deadlineT w)) timeGate 38 =
    some (bit (decide (w.timestamp < deadlineT w)), observedSlot w) := rfl

theorem checkRecipient (w : World) :
    jump w (observedSlot w) addressGate 38 =
    some (shiftRight (instr w) 160, stacked (observedSlot w) (instr w)) := rfl

end Ghost.Guard

#print axioms Ghost.Guard.slotRequest
#print axioms Ghost.Guard.overflowHeight
#print axioms Ghost.Guard.checkHeight
#print axioms Ghost.Guard.overflowTime
#print axioms Ghost.Guard.checkTime
#print axioms Ghost.Guard.checkRecipient
