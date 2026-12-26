import MarkerFault

namespace Ghost.MarkerSearch
open Ghost.Quota

abbrev Lists := Nat → Reader

def Ready (h : Hint) (r : Lists) (fuel cap : Nat) :=
  ∀ index, bypass h index = false → Valid h (r index) fuel cap

def typedLists (r : Lists) := ∀ index, Typed (r index)

theorem nextMonotone (cap : Nat) (s : Address) : s.index ≤ (next cap s).index := by
  unfold next
  split
  · exact Nat.le_refl _
  · split <;> simp

theorem nextWithin (cap : Nat) (s : Address) (width : cap ≤ capacity)
    (pos : s.position < cap) (idx : s.index ≤ maxHeight) :
    (next cap s).index ≤ maxHeight ∧ (next cap s).position < cap ∧
    (next cap s).position ≤ maxPosition ∧ s.position+1 ≤ capacity := by
  have maximum : capacity = maxPosition+1 := by decide
  unfold next
  split
  · simp only; omega
  · split <;> simp only <;> omega

theorem finalPosition (cap : Nat) :
    next cap ⟨maxHeight,cap-1⟩ = ⟨maxHeight,0⟩ := by
  simp [next]

-- A finite observation budget lets this theorem cover the entire Go
-- uint64 loop without needing a physical store of that size.
inductive Found where
  | slot (s : Address)
  | fault (index : Nat) (last : Option Nat)
  | exhausted
  | pending
  deriving DecidableEq

def firstFree (count : Nat → Answer) (cap : Nat) : Nat → Nat → Found
  | 0,_ => .pending
  | steps+1,index =>
    let a := count index
    match a.count with
    | none => .fault index a.positions.getLast?
    | some n =>
      if n < cap then .slot ⟨index,n⟩
      else if index = maxHeight then .exhausted
      else firstFree count cap steps (index+1)

def allPoints (r : Lists) (fuel cap : Nat) (index : Nat) :=
  search (r index) maxHeight fuel 0 cap

def reused (h : Hint) (r : Lists) (fuel cap : Nat) (index : Nat) :=
  (markerCount index h (r index) fuel cap).logical

theorem originalIndexes (h : Hint) (r : Lists) (fuel cap : Nat)
    (word : typedLists r) (ok : Ready h r fuel cap) :
    reused h r fuel cap = allPoints r fuel cap := by
  funext index
  exact (exactSearch _ _ _ _ _ (word index) (ok index)).1

theorem noPastEnd (count : Nat → Answer) (cap steps index : Nat)
    (valid : index ≤ maxHeight) (enough : maxHeight-index < steps) :
    firstFree count cap steps index ≠ .pending := by
  induction steps generalizing index with
  | zero => omega
  | succ steps ih =>
    rw [firstFree]
    split
    · simp
    · split
      · simp
      · split
        · simp
        · exact ih _ (by omega) (by omega)

theorem foundCount (count : Nat → Answer) (cap steps index : Nat) (s : Address)
    (startOK : index ≤ maxHeight) (found : firstFree count cap steps index = .slot s) :
    (count s.index).count = some s.position ∧ s.position < cap ∧ index ≤ s.index ∧ s.index ≤ maxHeight := by
  induction steps generalizing index with
  | zero => contradiction
  | succ steps ih =>
    rw [firstFree] at found
    split at found
    · contradiction
    · next n value =>
      split at found
      · next free =>
        cases found
        exact ⟨value,free,Nat.le_refl _,startOK⟩
      · split at found
        · contradiction
        · obtain ⟨a,b,c,d⟩ := ih _ (by omega) found
          exact ⟨a,b,by omega,d⟩

def nextFree (h : Hint) (r : Lists) (fuel cap : Nat) :=
  firstFree (reused h r fuel cap) cap (maxHeight+1) 0

theorem sameNextFree (h : Hint) (r : Lists) (fuel cap : Nat)
    (word : typedLists r) (ok : Ready h r fuel cap) :
    nextFree h r fuel cap = firstFree (allPoints r fuel cap) cap (maxHeight+1) 0 ∧
    nextFree h r fuel cap ≠ .pending := by
  rw [nextFree,originalIndexes _ _ _ _ word ok]
  exact ⟨rfl,noPastEnd _ _ _ _ (Nat.zero_le _) (by omega)⟩

theorem slotFits (h : Hint) (r : Lists) (fuel cap : Nat) (s : Address)
    (width : cap ≤ capacity) (found : nextFree h r fuel cap = .slot s) :
    s.index ≤ maxHeight ∧ s.position ≤ maxPosition := by
  have bounds := foundCount _ _ _ _ _ (Nat.zero_le _) found
  have maximum : capacity = maxPosition+1 := by decide
  omega

#print axioms nextMonotone
#print axioms nextWithin
#print axioms finalPosition
#print axioms originalIndexes
#print axioms noPastEnd
#print axioms foundCount
#print axioms sameNextFree
#print axioms slotFits

end Ghost.MarkerSearch
