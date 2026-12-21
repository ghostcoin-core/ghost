import Execute

namespace Ghost.Guard

/-- The address is checked against the layout even when a conditional
transfer falls through. Every branch outside dispatch targets REVERT. -/
def jump (w : World) (s : State) (b : Block) (target : Nat) : Option (Nat × State) := do
  let t ← straight w s b.body
  match t.stack with
  | dst :: flag :: rest =>
    if b.tailByte = 0x57 ∧ dst = target then some (flag, {t with stack := rest})
    else none
  | _ => none

def next (w : World) (s : State) (b : Block) : Option State := do
  let (flag, t) ← jump w s b 38
  if flag = 0 then some t else none

def walk (w : World) (s : State) : List Block → Option State
  | [] => some s
  | b :: bs => (next w s b).bind (fun t => walk w t bs)

def run (w : World) : Option State := do
  let (r, s) ← jump w empty releaseSelector 43
  if r ≠ 0 then walk w s releaseSteps
  else
    let (c, t) ← jump w s cancelSelector 185
    if c ≠ 0 then walk w t cancelSteps else none

def tag (w : World) := shiftRight (w.data 0) 224

def releaseEntry (w : World) : State := ⟨[tag w], [], []⟩

theorem emptyRevert (w : World) (s : State) :
    straight w s failStop.body = some {s with stack := 0 :: 0 :: s.stack} ∧
    failStop.tailByte = 0xfd := ⟨rfl, rfl⟩

theorem zeroBit (b : Bool) : bit b = 0 ↔ b = false := by cases b <;> decide

theorem boolAnd (a b : Bool) :
    (bit a &&& bit b) ≠ 0 ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem andZero (a b : Bool) :
    (bit a &&& bit b) = 0 ↔ ¬(a = true ∧ b = true) := by
  cases a <;> cases b <;> decide

theorem firstJump (w : World) :
    jump w empty releaseSelector 43 =
      some (bit (decide (36 = w.size)) &&& bit (decide (1741957771 = tag w)), releaseEntry w) :=
  rfl

theorem secondJump (w : World) :
    jump w (releaseEntry w) cancelSelector 185 =
      some (bit (decide (516 = w.size)) &&& bit (decide (3585260519 = tag w)), empty) :=
  rfl

theorem dispatch (w : World) :
    run w =
      if 36 = w.size ∧ 1741957771 = tag w then walk w (releaseEntry w) releaseSteps
      else if 516 = w.size ∧ 3585260519 = tag w then walk w empty cancelSteps
      else none := by
  simp [run, firstJump, secondJump, andZero]
  <;> grind

end Ghost.Guard

#print axioms Ghost.Guard.emptyRevert
#print axioms Ghost.Guard.zeroBit
#print axioms Ghost.Guard.boolAnd
#print axioms Ghost.Guard.andZero
#print axioms Ghost.Guard.firstJump
#print axioms Ghost.Guard.secondJump
#print axioms Ghost.Guard.dispatch
