import FlowTrials

namespace Ghost.VMStateful

open Ghost.VMFlow
open Ghost.VMCalls (Cell CounterInvariant credits reserves)

-- SSTORE prices only the first matching key. Carry the other account's
-- clear credits and reserves behind an existing or clean key-zero slot.
-- These accounting entries never appear as storage or journal edits.
def hidden (xs : List Slot) : List Slot := xs.map fun x => ⟨0,x.cell⟩

def clean (p : Program) : Slot :=
  let n := lookup 0 p.initial
  ⟨0,⟨n,n⟩⟩

def park (p : Program) (active other : List Slot) :=
  active ++ clean p :: hidden other

def Holds (other slots : List Slot) : Prop :=
  ∃ current rest, slots = ⟨0,current⟩ :: (hidden other ++ rest)

def active (other slots : List Slot) := slots.take 1 ++ slots.drop (other.length+1)

theorem hiddenFocus (p : Program) {key : Nat} (away : key ≠ 0) (other xs : List Slot) :
    focus p key (hidden other ++ xs) =
      let f := focus p key xs
      {f with pre := hidden other ++ f.pre} := by
  induction other with
  | nil => rfl
  | cons x more ih =>
    rw [show hidden (x::more) = ⟨0,x.cell⟩ :: hidden more from rfl,
      List.cons_append,focusCons,if_neg (Ne.symm away),ih]
    rfl

theorem invisible (p : Program) (xs other : List Slot) (key : Nat) :
    (focus p key (park p xs other)).cell = (focus p key xs).cell := by
  induction xs with
  | nil =>
    change (focus p key (clean p :: hidden other)).cell = _
    rw [focusCons]
    by_cases zero : key = 0
    · subst key
      rfl
    · simp only [clean,if_neg (Ne.symm zero)]
      have same := hiddenFocus p zero other []
      rw [List.append_nil] at same
      rw [same]
  | cons x rest ih =>
    unfold park at *
    rw [List.cons_append,focusCons,focusCons p key x rest]
    split
    · rfl
    · exact ih

theorem readParked (p : Program) (xs other : List Slot) :
    readSlot p (park p xs other) = readSlot p xs := by
  funext key
  exact congrArg Cell.current (invisible p xs other key)

theorem parked (p : Program) (xs : List Slot) : Holds xs (park p [] xs) :=
  ⟨(clean p).cell,[],by rw [List.append_nil]; rfl⟩

theorem storeParked {other xs : List Slot} (kept : Holds other xs) (p : Program)
    (key value : Nat) :
    Holds other ((focus p key xs).write key value) := by
  obtain ⟨current,rest,rfl⟩ := kept
  rw [focusCons]
  by_cases zero : key = 0
  · subst key
    exact ⟨_,rest,rfl⟩
  · rw [if_neg (Ne.symm zero),hiddenFocus p zero]
    exact ⟨current,(focus p key rest).write key value,by simp [Focus.write,List.append_assoc]⟩

theorem summaryCells (p : Program) (xs other : List Slot) :
    credits (cells (park p xs other)) = credits (cells xs) + credits (cells other) ∧
    reserves (cells (park p xs other)) = reserves (cells xs) + reserves (cells other) := by
  simp [credits,reserves,cells,park,hidden,clean,List.map_map,Function.comp_def,
    Cell.pending,Cell.reserve]

theorem switched (p : Program) {other xs : List Slot} (kept : Holds other xs) :
    credits (cells (park p other (active other xs))) = credits (cells xs) ∧
    reserves (cells (park p other (active other xs))) = reserves (cells xs) := by
  obtain ⟨current,rest,rfl⟩ := kept
  rw [(summaryCells p _ _).1,(summaryCells p _ _).2]
  have restore : active other (⟨0,current⟩ :: (hidden other ++ rest)) = ⟨0,current⟩ :: rest := by
    simp [active,show other.length = (hidden other).length by simp [hidden]]
  rw [restore]
  simp [credits,reserves,cells,hidden,List.map_map,Function.comp_def,Nat.add_left_comm]

variable {gas budget hold grant counter : Nat} {other xs : List Slot}

theorem enterCounter (p : Program)
    (old : CounterInvariant budget gas counter (cells other)) (split : hold + grant ≤ gas) :
    CounterInvariant (budget-hold) grant counter (cells (park p [] other)) := by
  obtain ⟨width,clears,paid⟩ := old
  obtain ⟨credit,stored⟩ := summaryCells p [] other
  change _ = 0 + _ at credit stored
  refine ⟨by omega,?_,?_⟩ <;> omega

theorem leaveCounter (p : Program)
    (old : CounterInvariant (budget-hold) grant counter (cells xs))
    (kept : Holds other xs) (small : budget < 2^63) (funded : hold ≤ budget) :
    CounterInvariant budget (hold+grant) counter (cells (park p other (active other xs))) := by
  obtain ⟨_,clears,paid⟩ := old
  obtain ⟨credit,stored⟩ := switched p kept
  exact ⟨small,by omega,by omega⟩

end Ghost.VMStateful

#print axioms Ghost.VMStateful.hiddenFocus
#print axioms Ghost.VMStateful.invisible
#print axioms Ghost.VMStateful.readParked
#print axioms Ghost.VMStateful.parked
#print axioms Ghost.VMStateful.storeParked
#print axioms Ghost.VMStateful.summaryCells
#print axioms Ghost.VMStateful.switched
#print axioms Ghost.VMStateful.enterCounter
#print axioms Ghost.VMStateful.leaveCounter
