import CopyUpdates

namespace Ghost.StateCopy

abbrev Edits := List (Key × Stored)

/-- Writes are listed most recent first. A copy emits no write. -/
inductive History (hash : Nat → Nat) (base : Values) : Fields → Edits → Prop
  | start : History hash base {} []
  | set {s : Fields} {edits : Edits} (previous : History hash base s edits)
      (k : Key) (v : Stored) :
      History hash base (update hash base s k v) ((k, v) :: edits)
  | copy {s : Fields} {edits : Edits} (previous : History hash base s edits)
      (o : Orders) (visits : Visits s o) :
      History hash base (copyFields s o) edits

def newest (key : Key) : Edits → Option Stored
  | [] => none
  | (k, v) :: tail => if key = k then some v else newest key tail

def Separate (hash : Nat → Nat) := ∀ a b, hash a = hash b → a = b

variable {hash : Nat → Nat} {base : Values} {s : Fields} {edits : Edits}

theorem noWrites (hash : Nat → Nat) (base : Values) (k : Key) :
    current hash base {} k = base k ∧ first {} k = none := by
  cases k <;> exact ⟨rfl, rfl⟩

theorem latestWrite (sep : Separate hash) (run : History hash base s edits) (j : Key) :
    staged hash s j = newest j edits := by
  induction run with
  | start => cases j <;> rfl
  | copy _ o visits ih => rwa [copyExact _ o visits]
  | set _ k v ih =>
    by_cases eq : j = k
    · subst j
      simp [updatedHere, newest]
    · rw [differentStaged _ _ _ _ _ _ eq sep, ih]
      simp [newest, eq]

theorem readCurrent (sep : Separate hash) (run : History hash base s edits) (j : Key) :
    current hash base s j = (newest j edits).getD (base j) := by
  rw [current, latestWrite sep run]

theorem firstModified (hash : Nat → Nat) (base : Values) (s : Fields) (j : Key)
    (v : Stored) (miss : first s j = none) (clean : current hash base s j = base j) :
    first (update hash base s j v) j = some (base j) := by
  cases j with
  | account a => rw [accountOrigin, miss, freshAccount]
  | slot a h => rw [storageOrigin, miss, freshSlot, clean]

theorem originalEntry (sep : Separate hash) (run : History hash base s edits) (j : Key) :
    first s j = (newest j edits).map (fun _ => base j) := by
  induction run with
  | start => cases j <;> rfl
  | copy _ o visits ih => rwa [copyExact _ o visits]
  | @set before prior prev k v ih =>
    by_cases eq : j = k
    · subst k
      simp only [newest, if_true, Option.map_some]
      cases e : newest j prior with
      | none =>
        rw [e] at ih
        exact firstModified hash base before j v ih (by simp [readCurrent sep prev, e])
      | some x =>
        rw [e] at ih
        exact oldValueStays _ _ _ _ _ _ ih
    · rw [differentOrigin _ _ _ _ _ _ eq, ih]
      simp [newest, eq]

theorem originRecorded (sep : Separate hash) (run : History hash base s edits) (j : Key) :
    (first s j).isSome = (newest j edits).isSome := by
  simp [originalEntry sep run]

theorem untouched (sep : Separate hash) (run : History hash base s edits) (j : Key)
    (miss : newest j edits = none) :
    first s j = none ∧ current hash base s j = base j := by
  simp [originalEntry sep run, readCurrent sep run, miss]

theorem addedKey (sep : Separate hash) (run : History hash base s edits) (j : Key)
    (empty : base j = none) (present : (newest j edits).isSome) :
    first s j = some none := by
  rw [originalEntry sep run]
  cases e : newest j edits <;> simp_all

theorem overwrittenKey (sep : Separate hash) (run : History hash base s edits) (j : Key)
    (v : List UInt8) (prior : base j = some v) (present : (newest j edits).isSome) :
    first s j = some (some v) := by
  rw [originalEntry sep run]
  cases e : newest j edits <;> simp_all

/-- Recover the parent at every account and slot, including fresh entries,
keys cleared in this block and keys that were left untouched. -/
theorem restoreAll (sep : Separate hash) (run : History hash base s edits) :
    restored hash base s = base := by
  funext j
  rw [restored, originalEntry sep run, readCurrent sep run]
  cases newest j edits <;> rfl

theorem restoreCopy (sep : Separate hash) (run : History hash base s edits)
    (o : Orders) (all : Visits s o) :
    restored hash base (copyFields s o) = base :=
  restoreAll sep (.copy run o all)

theorem independentChildren (sep : Separate hash) (run : History hash base s edits)
    (o : Orders) (all : Visits s o) (k : Key) (left right : Stored) :
    let a := update hash base s k left
    let b := update hash base (copyFields s o) k right
    current hash base a k = left ∧ current hash base b k = right ∧
    restored hash base a = base ∧ restored hash base b = base :=
  ⟨currentHere _ _ _ _ _, currentHere _ _ _ _ _,
   restoreAll sep (.set run k left), restoreAll sep (.set (.copy run o all) k right)⟩

#print axioms noWrites
#print axioms latestWrite
#print axioms readCurrent
#print axioms firstModified
#print axioms originalEntry
#print axioms originRecorded
#print axioms untouched
#print axioms addedKey
#print axioms overwrittenKey
#print axioms restoreAll
#print axioms restoreCopy
#print axioms independentChildren

end Ghost.StateCopy
