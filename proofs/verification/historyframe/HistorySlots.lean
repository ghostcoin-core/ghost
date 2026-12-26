import HistoryFrameLayout

namespace Ghost.HistoryFrame
open Ghost.Range

-- The empty result is Go's nil slice. A nonempty slice carries its
-- entries in the same order as the input block.
abbrev Slots := Option (List Slot)

inductive Failure where
  | io (code : Nat)
  | noHead
  | headLength (size : Nat)
  | tooLow (height : Nat)
  | noncanonical (height : Nat)
  | unapplied
  | entryLength (size : Nat)
  | mismatch (height : Nat)
  deriving DecidableEq

inductive Result (α : Type) where
  | ok (value : α)
  | error (failure : Failure)
  deriving DecidableEq

def Result.map {α β : Type} (f : α → β) : Result α → Result β
  | .ok x => .ok (f x)
  | .error e => .error e

def blockFrame (enc : Bytes) : Result (Nat × Bytes) :=
  if badSize enc.length then .error (.entryLength enc.length)
  else .ok (numberOf enc,payload enc)

-- Indexed writes into the exact-sized output. Each step consumes 13
-- bytes from the remaining input slice, including the last iteration.
def fill : Nat → Bytes → List Slot
  | 0,_ => []
  | n+1,b => slotAt b :: fill n (step b)

def decodeSlots (b : Bytes) : Slots :=
  if b.length = 0 then none else some (fill (rowCount b.length) b)

def decodeBlock (enc : Bytes) :=
  (blockFrame enc).map (fun (height,b) => (height,decodeSlots b))

-- The earlier reader appended each slot starting with a nil slice. Fuel
-- starts at the byte length, which is sufficient on every admitted input.
def appended : Nat → Bytes → List Slot → List Slot
  | 0,_,rows => rows
  | fuel+1,b,rows =>
    if b.length = 0 then rows
    else appended fuel (step b) (rows ++ [slotAt b])

def oldSlots (b : Bytes) : Slots :=
  if b.length = 0 then none else some (appended b.length b [])

def oldDecode (enc : Bytes) : Result (Nat × Slots) :=
  if enc.length < 8 ∨ (enc.length-8)%13 ≠ 0 then .error (.entryLength enc.length)
  else .ok (read (enc.take 8),oldSlots (enc.drop 8))

theorem exactSize (size : Nat) :
    badSize size = false ↔ ∃ n, size = headerSize + n * slotSize := by
  simp [badSize,headerSize,slotSize]
  constructor
  · intro h
    exact ⟨(size-8)/13,by omega⟩
  · rintro ⟨n,h⟩
    omega

theorem frameLength (enc : Bytes) (ok : badSize enc.length = false) :
    (payload enc).length = rowCount (payload enc).length * slotSize ∧
    (enc.take headerSize).length = headerSize := by
  obtain ⟨n,h⟩ := (exactSize _).mp ok
  simp [payload,rowCount,headerSize,slotSize,List.length_take] at *
  omega

theorem invalidLength (enc : Bytes) (bad : badSize enc.length = true) :
    decodeBlock enc = .error (.entryLength enc.length) := by
  simp [decodeBlock,blockFrame,bad,Result.map]

theorem outputSize (n : Nat) (b : Bytes) : (fill n b).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [fill,ih]

theorem outputOrder (n i : Nat) (b : Bytes) (live : i < n) :
    (fill n b)[i]? = some (slotAt (b.drop (i * slotSize))) := by
  induction n generalizing b i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [fill]
    | succ i =>
      have tail := ih i (step b) (by omega)
      simpa [fill,step,Nat.succ_mul,Nat.add_comm] using tail

theorem slotBounds (b : Bytes) (n i : Nat) (size : b.length = n * slotSize) (live : i < n) :
    let rest := b.drop (i * slotSize)
    13 ≤ rest.length ∧ ((rest.drop 1).take 8).length = 8 ∧ ((rest.drop 9).take 4).length = 4 := by
  simp [List.length_take,slotSize] at *
  omega

theorem appendedOrder (n fuel : Nat) (b : Bytes) (rows : List Slot)
    (enough : n ≤ fuel) (size : b.length = n * slotSize) :
    appended fuel b rows = rows ++ fill n b := by
  induction n generalizing b fuel rows with
  | zero =>
    simp at size
    cases fuel <;> simp [appended,fill,size]
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have live : b.length ≠ 0 := by unfold slotSize at size; omega
      have rest : (step b).length = n * slotSize := by
        rw [step,List.length_drop,size,Nat.succ_mul,Nat.add_sub_cancel]
      rw [appended,if_neg live,ih fuel _ _ (by omega) rest]
      simp [fill]

theorem sameSlots (b : Bytes) (aligned : b.length = rowCount b.length * slotSize) :
    decodeSlots b = oldSlots b := by
  have enough : rowCount b.length ≤ b.length := by unfold rowCount slotSize; omega
  simp [decodeSlots,oldSlots,appendedOrder _ _ _ [] enough aligned]

theorem sameDecode (enc : Bytes) : decodeBlock enc = oldDecode enc := by
  cases h : badSize enc.length
  · have slots := sameSlots _ (frameLength enc h).1
    have valid : ¬ (enc.length < 8 ∨ (enc.length-8)%13 ≠ 0) := by
      simpa [badSize,slotSize] using h
    simp [decodeBlock,blockFrame,h,slots,oldDecode,valid,Result.map,numberOf,headerSize]
    rfl
  · have invalid : enc.length < 8 ∨ (enc.length-8)%13 ≠ 0 := by
      simpa [badSize,slotSize] using h
    rw [invalidLength _ h,oldDecode,if_pos invalid]

theorem emptyNil : decodeSlots [] = none := by rfl

theorem nonemptySize (b : Bytes) (live : b.length ≠ 0) :
    ∃ xs, decodeSlots b = some xs ∧ xs.length = b.length / 13 := by
  exact ⟨_,if_neg live,outputSize _ _⟩

#print axioms exactSize
#print axioms frameLength
#print axioms invalidLength
#print axioms outputSize
#print axioms outputOrder
#print axioms slotBounds
#print axioms appendedOrder
#print axioms sameSlots
#print axioms sameDecode
#print axioms emptyNil
#print axioms nonemptySize

end Ghost.HistoryFrame
