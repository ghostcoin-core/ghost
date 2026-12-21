import Branches

namespace Ghost.Guard

/-- Read a concrete slice of the native invocation. Only whole ABI words
or the first four bytes of a word are read. Treat a partial overlap as a
model error. The call arguments below reduce without any such overlap. -/
def view (start size : Nat) : List Write → Option Nat
  | [] => none
  | .word a v :: ws =>
    if start = a ∧ size = 32 then some v
    else if start = a ∧ size = 4 then some (shiftRight v 224)
    else if start + size ≤ a ∨ a + 32 ≤ start then view start size ws else none
  | .copy a _ n :: ws | .reply a n :: ws =>
    if start + size ≤ a ∨ a + n ≤ start then view start size ws else none

def method (m : Message) := view m.start 4 m.writes
def arg (m : Message) (i : Nat) := view (m.start + 4 + 32 * i) 32 m.writes

theorem readsMarker (w : World) :
    method (slotMessage w) = some 3030820362 ∧ arg (slotMessage w) 0 = some (w.data 4) ∧
    (slotMessage w).bytes = 36 ∧ (slotMessage w).room = 15 * 32 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem payDestination (w : World) :
    method (payMessage w) = some 2547310439 ∧ (payMessage w).bytes = 100 ∧
    arg (payMessage w) 0 = some (w.data 4) ∧ arg (payMessage w) 1 = some (instr w) ∧
    arg (payMessage w) 2 = some (remaining w) := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem readsAction :
    method markerMessage = some 3620013541 ∧ markerMessage.bytes = 4 ∧
    method settleMessage = some 1665374234 ∧ settleMessage.bytes = 4 ∧
    markerMessage.room = 32 ∧ settleMessage.room = 64 := by decide

theorem recommitDestination (w : World) :
    method (recommitMessage w) = some 1554544104 ∧ (recommitMessage w).bytes = 580 ∧
    arg (recommitMessage w) 0 = some (actionMarker w) ∧
    arg (recommitMessage w) 1 = some (w.data 4) ∧
    arg (recommitMessage w) 2 = some (w.data 36) ∧
    arg (recommitMessage w) 3 = some (balance w) ∧
    arg (recommitMessage w) 4 = some 160 ∧ arg (recommitMessage w) 5 = some 380 ∧
    (recommitMessage w).writes.head? = some (.copy 196 132 384) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Ghost.Guard

#print axioms Ghost.Guard.readsMarker
#print axioms Ghost.Guard.payDestination
#print axioms Ghost.Guard.readsAction
#print axioms Ghost.Guard.recommitDestination
