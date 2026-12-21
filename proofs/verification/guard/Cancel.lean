import Pay

namespace Ghost.Guard

def markerMessage : Message :=
  ⟨true, 96, 0, 768, 4, 800, 32, [.word 768 (callHead 3620013541)]⟩

def withMarker : State :=
  ⟨[], .reply 800 32 :: markerMessage.writes, [markerMessage]⟩

def settleMessage : Message :=
  ⟨true, 96, 0, 768, 4, 832, 64, .word 768 (callHead 1665374234) :: withMarker.writes⟩

def withSettlement : State :=
  ⟨[], .reply 832 64 :: settleMessage.writes, [settleMessage, markerMessage]⟩

def actionMarker (w : World) := w.response 800 0
def debit (w : World) := w.response 832 0
def balance (w : World) := w.response 832 1

def recommitMessage (w : World) : Message :=
  ⟨false, 96, 0, 0, 580, 0, 0,
   .copy 196 132 384 :: .word 164 380 :: .word 132 160 :: .word 100 (balance w) ::
   .word 68 (w.data 36) :: .word 36 (w.data 4) :: .word 4 (actionMarker w) ::
   .word 0 (callHead 1554544104) :: withSettlement.writes⟩

def recommitted (w : World) : State :=
  ⟨[], (recommitMessage w).writes, [recommitMessage w, settleMessage, markerMessage]⟩

theorem noteOffset (w : World) :
    jump w empty cancelOffset 38 =
    some (bit (decide (bit (decide (96 = w.data 68)) = 0)), empty) := rfl

theorem noteLength (w : World) :
    jump w empty cancelLength 38 =
    some (bit (decide (bit (decide (380 = w.data 100)) = 0)), empty) := rfl

theorem identifyAction (w : World) :
    jump w empty markerQuery 38 =
    some (bit (decide (bit (w.accept markerMessage) = 0)), withMarker) := rfl

theorem settlementRequest (w : World) :
    jump w withMarker settlementQuery 38 =
    some (bit (decide (bit (w.accept settleMessage) = 0)), withSettlement) := rfl

theorem recommitRequest (w : World) :
    jump w withSettlement recommitCall 38 =
    some (bit (decide (bit (w.accept (recommitMessage w)) = 0)), recommitted w) := rfl

theorem cancelPath (w : World) (t : State) :
    walk w empty cancelSteps = some t ↔
      96 = w.data 68 ∧ 380 = w.data 100 ∧
      w.accept markerMessage = true ∧ w.accept settleMessage = true ∧
      w.accept (recommitMessage w) = true ∧ recommitted w = t := by
  unfold cancelSteps
  rw [continueOn (noteOffset w), continueOn (noteLength w), continueOn (identifyAction w),
      continueOn (settlementRequest w), continueOn (recommitRequest w),
      walk, Option.some.injEq, zeroTest, zeroTest, zeroTest, zeroTest, zeroTest,
      decide_eq_true_eq, decide_eq_true_eq]

end Ghost.Guard

#print axioms Ghost.Guard.noteOffset
#print axioms Ghost.Guard.noteLength
#print axioms Ghost.Guard.identifyAction
#print axioms Ghost.Guard.settlementRequest
#print axioms Ghost.Guard.recommitRequest
#print axioms Ghost.Guard.cancelPath
