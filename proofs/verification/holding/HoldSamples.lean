import HoldView

namespace Ghost.HoldCheck

structure Case where
  issued : Nat
  life : Nat
  first : Nat
  last : Nat
  mode : Nat
  stage : Nat
  valid : Bool
  result : Answer
  after : Nat

def trial : Question Nat := ⟨1,7,3,4⟩

def sampleView (mode : Nat) : View Nat :=
  ⟨if mode = 1 then 2 else 1,
   match mode with | 2 => 8 | 3 => 6 | 8 => 12 | _ => 9,
   fun h => if h ≠ 7 then none else match mode with | 4 => none | 5 => some 7 | _ => some 3,
   fun h => if h < 9 then none else match mode with | 6 => none | 7 => some 8 | _ => some 4⟩

def slotCode : Slot → Nat
  | none => 0
  | some e => if e.used then 2 else 1

def initial (s : Case) : Slot :=
  if s.stage = 0 then none else some ⟨deadline s.issued s.life,decide (s.stage = 2)⟩

def agrees (s : Case) :=
  let actual := answer (sampleView s.mode) trial s.valid s.first s.last (initial s)
  decide (actual.1 = s.result) && slotCode actual.2 == s.after

theorem nextBlock : matchesView (sampleView 8) trial = true := by decide

theorem changed : ∀ m : Fin 9, matchesView (sampleView m.val) trial = true ↔
    m.val = 0 ∨ m.val = 8 := by decide

end Ghost.HoldCheck

#print axioms Ghost.HoldCheck.nextBlock
#print axioms Ghost.HoldCheck.changed
