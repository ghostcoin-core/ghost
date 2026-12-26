import FlowBytes

namespace Ghost.VMFlow

open Ghost.VMCalls (Cell CounterInvariant credits reserves)

def readSlot (p : Program) (slots : List Slot) (key : Nat) :=
  (focus p key slots).cell.current

theorem focusCons (p : Program) (key : Nat) (x : Slot) (xs : List Slot) :
    focus p key (x::xs) = if x.key = key then ⟨[],x.cell,xs⟩ else
      let rest := focus p key xs
      {rest with pre := x :: rest.pre} := by
  by_cases same : x.key = key
  · simp [focus,same]
  · simp [focus,same]
    split <;> rfl

theorem readCons (p : Program) (key : Nat) (x : Slot) (xs : List Slot) :
    readSlot p (x::xs) key = if x.key = key then x.cell.current else readSlot p xs key := by
  unfold readSlot
  rw [focusCons]
  split <;> rfl

-- Later writes find the same cell and retain its original column.
theorem writeSame (p : Program) (xs : List Slot) (key value : Nat) :
    let f := focus p key xs
    (focus p key (f.write key value)).cell = f.cell.write value := by
  induction xs with
  | nil => simp [Focus.write,focus]
  | cons x xs ih =>
    by_cases eq : x.key = key
    · simp [focusCons,eq,Focus.write]
    · simp only [focusCons,if_neg eq,Focus.write,List.cons_append]
      exact ih

theorem writeOther (p : Program) (xs : List Slot) (key value other : Nat) (different : key ≠ other) :
    readSlot p ((focus p key xs).write key value) other = readSlot p xs other := by
  induction xs with
  | nil =>
    change readSlot p [⟨key,_⟩] other = _
    rw [readCons,if_neg different]
  | cons x xs ih =>
    rw [readCons,focusCons]
    by_cases eq : x.key = key
    · simp [eq,Focus.write,readCons,different]
    · rw [if_neg eq]
      change readSlot p (x :: (focus p key xs).write key value) other = _
      rw [readCons,ih]

def cells (slots : List Slot) := slots.map Slot.cell

theorem replaceCell (f : Focus) (key v : Nat) :
    cells (f.write key v) = cells f.pre ++ f.cell.write v :: cells f.post := by
  simp [cells,Focus.write]

theorem appendClean (xs : List Cell) (value : Nat) :
    credits (xs ++ [⟨value,value⟩]) = credits xs ∧
      reserves (xs ++ [⟨value,value⟩]) = reserves xs := by
  simp [credits,reserves,Cell.pending,Cell.reserve]

variable {budget gas counter : Nat} {slots : List Slot}

-- The first visit to an untracked key extends the list by one clean
-- cell. All other visits keep the same list in its original order.
theorem focused (p : Program) (key : Nat)
    (ok : CounterInvariant budget gas counter (cells slots)) :
    let slot := focus p key slots
    CounterInvariant budget gas counter (cells slot.pre ++ slot.cell :: cells slot.post) := by
  have splitAt := @List.takeWhile_append_dropWhile Slot (fun x => x.key != key) slots
  unfold focus
  cases tail : slots.dropWhile (fun x => x.key != key) with
  | nil =>
    rw [tail,List.append_nil] at splitAt
    simp only [splitAt]
    have amount := appendClean (cells slots) (lookup key p.initial)
    obtain ⟨width,clears,paid⟩ := ok
    exact ⟨width,by rw [show cells [] = [] by rfl,amount.1]; exact clears,
      by rw [show cells [] = [] by rfl,amount.1,amount.2]; exact paid⟩
  | cons x xs =>
    rw [tail] at splitAt
    have shape := congrArg cells splitAt
    simp only [cells,List.map_append,List.map_cons] at shape
    simp only [cells,shape]
    exact ok

theorem storeCost (c : Cell) (value : Nat) (available : Bool) :
    100 ≤ (c.quote value available).cost := by
  simp only [Cell.quote,VMCalls.storeQuote,VMCalls.warmRead,VMCalls.cleanSet,
    VMCalls.cleanReset,VMCalls.coldLoad]
  repeat' first | omega | dsimp only | split

end Ghost.VMFlow

#print axioms Ghost.VMFlow.focusCons
#print axioms Ghost.VMFlow.readCons
#print axioms Ghost.VMFlow.writeSame
#print axioms Ghost.VMFlow.writeOther
#print axioms Ghost.VMFlow.replaceCell
#print axioms Ghost.VMFlow.appendClean
#print axioms Ghost.VMFlow.focused
#print axioms Ghost.VMFlow.storeCost
