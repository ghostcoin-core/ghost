import StatefulReplay

namespace Ghost.VMStateful

open Ghost.VMFlow

-- A successful static frame can warm storage slots. Balances, committed
-- and transient words, refunds and emitted payloads must stay unchanged.
structure Fixed (before after : World) : Prop where
  slots : after.slots = before.slots
  temp : after.transient = before.transient
  refund : after.counter = before.counter
  logs : after.logs = before.logs

variable {w v u : World} {p : Program} {s : Machine} {a n : Nat} {x : Part} {f : Frame}

theorem Fixed.trans (first : Fixed w v) (last : Fixed v u) : Fixed w u :=
  ⟨last.slots.trans first.slots,last.temp.trans first.temp,
    last.refund.trans first.refund,last.logs.trans first.logs⟩

def stable (w : World) (write : Bool) : Step → Prop
  | .next t => write = false → Fixed w t.world
  | .halt h => h.why.success → Fixed w h.world

theorem stableAdvance {write : Bool} (p : Program) (s : Machine) (n : Nat)
    (noWrite : write = false → Fixed w s.world) : stable w write (advance p s n) := by
  unfold advance
  split
  · exact noWrite
  · exact fun h => by contradiction

theorem stableHandler (p : Program) (s : Machine) (i : Instruction) :
    stable s.world (writer i) (execute p s i) := by
  cases i with
  | stop | invalid | outside => exact fun _ => ⟨rfl,rfl,rfl,rfl⟩
  | exponent =>
    simp only [execute,exponentiate]
    split
    · exact fun h => by contradiction
    exact stableAdvance _ _ _ (fun _ => ⟨rfl,rfl,rfl,rfl⟩)
  | release =>
    simp only [execute,releaseFunds]
    split
    · exact fun h => by contradiction
    split
    · exact fun h => by contradiction
    split <;> exact fun _ => ⟨rfl,rfl,rfl,rfl⟩
  | plain op cost =>
    simp only [execute,ordinary]
    split
    · exact fun h => by contradiction
    split
    · exact fun _ => ⟨rfl,rfl,rfl,rfl⟩
    apply stableAdvance
    intro no
    have diff : op ≠ .tstore := by rintro rfl; contradiction
    simp only [flatWorld,if_neg diff]
    exact ⟨rfl,rfl,rfl,rfl⟩
  | inspect q =>
    simp only [execute,inspectAccount]
    split
    · exact fun h => by contradiction
    exact stableAdvance _ _ _ (fun _ => ⟨rfl,rfl,rfl,rfl⟩)
  | invoke k =>
    simp only [execute,invoke]
    split
    · exact fun h => by contradiction
    · exact fun h => by contradiction
    exact stableAdvance _ _ _ (fun _ => ⟨rfl,rfl,rfl,rfl⟩)
  | load =>
    simp only [execute,loadSlot]
    split
    · exact fun h => by contradiction
    exact stableAdvance _ _ _ (fun _ => ⟨rfl,rfl,rfl,rfl⟩)
  | store =>
    simp only [execute,storeSlot]
    split
    · exact fun h => by contradiction
    split
    · exact fun h => by contradiction
    split
    · exact fun h => by contradiction
    exact stableAdvance _ _ _ (fun h => by contradiction)
  | sized op =>
    simp only [execute,memory]
    split
    · exact fun h => by contradiction
    · exact fun h => by contradiction
    split
    · exact fun _ => ⟨rfl,rfl,rfl,rfl⟩
    split
    · exact fun h => by contradiction
    apply stableAdvance
    intro no
    have quiet : op.topics = none := by simpa [writer] using no
    simp only [afterMemory,emit,quiet]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem stableStep (p : Program) (s : Machine) :
    stable s.world (writer (decode (opcode p s))) (step p s) := by
  simp only [step]
  split
  · exact fun h => by contradiction
  · exact fun h => by contradiction
  · exact fun h => by contradiction
  · exact stableHandler _ _ _

theorem staticWalk (ran : walk p a true n s = some x) : Fixed s.world x.last.world := by
  induction n generalizing s x with
  | zero => cases ran; exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [walk] at ran
    split at ran
    · contradiction
    next gate =>
      have quiet : allowed (opcode p s) ∧ writes.contains (opcode p s) = false := by
        simpa [denied] using gate
      split at ran
      · contradiction
      next t move =>
        obtain ⟨tail,rest,rfl⟩ := Option.map_eq_some_iff.mp ran
        have stepOK := stableStep p s
        rw [move] at stepOK
        exact (stepOK ((writerExact _ _ quiet.1).1.trans quiet.2)).trans (ih (x := tail) rest)

theorem staticPlay (ran : play p a true n s = some f) (success : f.halt.why.success) :
    Fixed s.world f.halt.world := by
  obtain ⟨x,first,endEq⟩ := Option.bind_eq_some_iff.mp ran
  have early := staticWalk first
  simp only [finish] at endEq
  split at endEq
  · contradiction
  split at endEq
  · next _ stop =>
      cases endEq
      have stepOK := stableStep p x.last
      rw [stop] at stepOK
      exact early.trans (stepOK success)
  · split at endEq
    · cases endEq
      contradiction
    · contradiction

theorem staticResult {d : Request} (kind : d.k = .static)
    (ran : play d.child d.b d.ro n d.initial = some f) :
    keptValue d f = 0 ∧
    readSlot d.child (keptWorld d f).slots = readSlot d.child [] ∧
    (keptWorld d f).transient = [] ∧
    (after d f).counter = d.s.world.counter ∧ (after d f).logs = d.s.world.logs := by
  have zero : d.value = 0 := by rw [Request.value,kind]; rfl
  have ro : d.ro = true := by simp [Request.ro,kind]
  rw [ro] at ran
  cases success : f.halt.why.success with
  | false =>
    simp only [keptValue,keptWorld,after,success,Bool.false_eq_true,↓reduceIte]
    exact ⟨trivial,rfl,rfl,rfl,rfl⟩
  | true =>
    have unchanged := staticPlay ran success
    simp only [keptValue,keptWorld,after,success,↓reduceIte,unchanged.slots]
    exact ⟨zero,readParked _ _ _,unchanged.temp,unchanged.refund,unchanged.logs⟩

end Ghost.VMStateful

#print axioms Ghost.VMStateful.Fixed.trans
#print axioms Ghost.VMStateful.stableAdvance
#print axioms Ghost.VMStateful.stableHandler
#print axioms Ghost.VMStateful.stableStep
#print axioms Ghost.VMStateful.staticWalk
#print axioms Ghost.VMStateful.staticPlay
#print axioms Ghost.VMStateful.staticResult
