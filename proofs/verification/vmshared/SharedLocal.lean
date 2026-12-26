import SharedReplay

namespace Ghost.VMShared

open Ghost.VMFlow
open Ghost.VMStateful (Part Frame Run walk play finish allowed localInstruction localDispatch)
open Ghost.VMCalls (Work copyRun)
open Ghost.Rollback (Reference)

-- Local steps may journal changes even on an unfunded last instruction.
-- They never allocate their own revision. This gives an exact count of
-- live snapshots, including when the call target was already warm.
def localOnly : Work → Bool
  | .skip | .edit _ => true
  | .pair first last => localOnly first && localOnly last
  | .scope .. => false

theorem localStore (a key gas n value : Nat) (ro warm : Bool) (slot : VMCalls.Cell) :
    localOnly (VMCalls.storeWork gas ro slot value n a key warm) := by
  have counter (n v : Nat) : localOnly (VMCalls.counterEdit n v) := by
    unfold VMCalls.counterEdit
    split <;> rfl
  unfold VMCalls.storeWork
  split
  · rfl
  split <;> simp [localOnly,VMCalls.tentative,VMCalls.chargeEdits,counter]

theorem localHandler (p : Program) (a : Nat) (s : Machine) (i : Instruction)
    (ok : localInstruction i) : localOnly (edits p a s i) := by
  cases i with
  | store => exact localStore _ _ _ _ _ _ _ _
  | plain op fee =>
    cases op <;> try rfl
    simp only [edits]
    split <;> rfl
  | release | inspect | invoke => contradiction
  | sized op =>
    simp only [edits]
    split <;> split <;> rfl
  | _ => rfl

theorem localStep (p : Program) (a : Nat) (s : Machine)
    (ok : allowed (opcode p s)) : localOnly (actions p a s) := by
  rw [localDispatch] at ok
  simp only [actions]
  split
  · exact localHandler p a s _ ok
  · rfl

variable {p : Program} {s : Machine} {x : Part} {f : Frame} {n a : Nat}

theorem localWalk (early : walk p a false n s = some x) : localOnly x.body := by
  induction n generalizing x s with
  | zero => cases early; rfl
  | succ n ih =>
    simp only [walk] at early
    split at early
    · contradiction
    next ok =>
      split at early
      · contradiction
      obtain ⟨tail,rest,rfl⟩ := Option.map_eq_some_iff.mp early
      exact Bool.and_eq_true_iff.mpr ⟨localStep p a s (by simpa [VMStateful.denied] using ok),ih rest⟩

theorem localPlay (ran : play p a false n s = some f) : localOnly f.body := by
  obtain ⟨x,early,stop⟩ := Option.bind_eq_some_iff.mp ran
  simp only [finish] at stop
  split at stop
  · contradiction
  next ok =>
    split at stop
    · cases stop
      exact Bool.and_eq_true_iff.mpr ⟨localWalk early,localStep p a x.last (by simpa using ok)⟩
    · simp [VMStateful.denied] at stop

structure SingleCall (tr : Run) : Prop where
  early : localOnly tr.first.body
  child : localOnly tr.middle.body
  later : localOnly tr.last.body

theorem single {budget : Nat} {cuts : VMStateful.Cuts} {tr : Run}
    (ran : replay p budget cuts = some tr) : SingleCall tr := by
  obtain ⟨x,first,rest⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at rest
  split at rest
  · contradiction
  obtain ⟨f,second,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨tail,third,endEq⟩ := Option.bind_eq_some_iff.mp rest
  cases endEq
  exact ⟨localWalk first,localPlay second,localPlay third⟩

theorem noRevision {w : Work} (r : Reference) (simple : localOnly w) :
    (copyRun r w).live = r.live ∧ (copyRun r w).next = r.next := by
  induction w generalizing r with
  | scope => contradiction
  | pair x y a b =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp simple
    obtain ⟨one,two⟩ := a r first
    obtain ⟨three,four⟩ := b (copyRun r x) last
    exact ⟨three.trans one,four.trans two⟩
  | _ => exact ⟨rfl,rfl⟩

end Ghost.VMShared

#print axioms Ghost.VMShared.localStore
#print axioms Ghost.VMShared.localHandler
#print axioms Ghost.VMShared.localStep
#print axioms Ghost.VMShared.localWalk
#print axioms Ghost.VMShared.localPlay
#print axioms Ghost.VMShared.single
#print axioms Ghost.VMShared.noRevision
