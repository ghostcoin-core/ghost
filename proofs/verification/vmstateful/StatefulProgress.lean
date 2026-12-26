import StatefulSlots

namespace Ghost.VMStateful

open Ghost.VMFlow

-- The payload order is global to a transaction even when the emitting
-- account changes. The slots, in contrast, belong to individual accounts.
structure Preserves (w u : World) : Prop where
  stored : ∀ other, Holds other w.slots → Holds other u.slots
  logs : ∃ extra, u.logs = w.logs ++ extra

variable {w u v : World}

theorem same (unchanged : w.slots = u.slots) (fixed : w.logs = u.logs) :
    Preserves w u :=
  ⟨fun _ kept => unchanged ▸ kept,[],by rw [List.append_nil]; exact fixed.symm⟩

theorem join (first : Preserves w u) (last : Preserves u v) : Preserves w v := by
  obtain ⟨x,before⟩ := first.logs
  obtain ⟨y,after⟩ := last.logs
  exact ⟨fun other kept => last.stored other (first.stored other kept),x ++ y,
    by rw [after,before,List.append_assoc]⟩

def stateOf : Step → World
  | .next t => t.world
  | .halt h => h.world

theorem resumeState (p : Program) (s : Machine) (n : Nat) :
    stateOf (advance p s n) = s.world := by
  unfold advance
  split <;> rfl

theorem handlerState (p : Program) (s : Machine) (i : Instruction) :
    Preserves s.world (stateOf (execute p s i)) := by
  cases i with
  | stop | invalid | outside => exact same rfl rfl
  | exponent =>
    simp only [execute,exponentiate]
    split
    · exact same rfl rfl
    rw [resumeState]
    exact same rfl rfl
  | release =>
    simp only [execute,releaseFunds]
    split
    · exact same rfl rfl
    split
    · exact same rfl rfl
    split <;> exact same rfl rfl
  | plain op cost =>
    simp only [execute,ordinary]
    split
    · exact same rfl rfl
    split
    · exact same rfl rfl
    rw [resumeState]
    simp only [flatWorld]
    split <;> exact same rfl rfl
  | inspect q =>
    simp only [execute,inspectAccount]
    split
    · exact same rfl rfl
    rw [resumeState]
    exact same rfl rfl
  | invoke k =>
    simp only [execute,invoke]
    split
    · exact same rfl rfl
    · exact same rfl rfl
    rw [resumeState]
    exact same rfl rfl
  | load =>
    simp only [execute,loadSlot]
    split
    · exact same rfl rfl
    rw [resumeState]
    exact same rfl rfl
  | store =>
    simp only [execute,storeSlot]
    split
    · exact same rfl rfl
    split
    · exact same rfl rfl
    split
    · exact same rfl rfl
    rw [resumeState]
    exact ⟨fun _ h => storeParked h p _ _,[],(List.append_nil _).symm⟩
  | sized op =>
    simp only [execute,memory]
    split
    · exact same rfl rfl
    · exact same rfl rfl
    split
    · exact same rfl rfl
    split
    · exact same rfl rfl
    rw [resumeState]
    refine ⟨fun _ h => h,?_⟩
    simp only [afterMemory,emit]
    split
    · exact ⟨[],(List.append_nil _).symm⟩
    · exact ⟨_,rfl⟩

theorem progress (p : Program) (s : Machine) : Preserves s.world (stateOf (step p s)) := by
  simp only [step]
  split
  · exact same rfl rfl
  · exact same rfl rfl
  · exact same rfl rfl
  · exact handlerState _ _ _

end Ghost.VMStateful

#print axioms Ghost.VMStateful.same
#print axioms Ghost.VMStateful.join
#print axioms Ghost.VMStateful.resumeState
#print axioms Ghost.VMStateful.handlerState
#print axioms Ghost.VMStateful.progress
