import CopyMaps

namespace Ghost.StateCopy

/-- Slot labels are already the stored slot hashes. An account key has no
slot. The address projection is supplied by the caller. -/
inductive Key where
  | account (address : Nat)
  | slot (address label : Nat)
  deriving DecidableEq, Repr

abbrev Values := Key → Stored

def readNested (s : Nested) (a h : Nat) : Option Stored :=
  (s a).bind (fun row => row h)

def putNested (s : Nested) (a h : Nat) (v : Option Stored) : Nested :=
  write s a (some (write ((s a).getD emptyRows) h v))

def staged (hash : Nat → Nat) (s : Fields) : Key → Option Stored
  | .account a => s.accounts (hash a)
  | .slot a h => readNested s.storages (hash a) h

def first (s : Fields) : Key → Option Stored
  | .account a => s.accountsOrigin a
  | .slot a h => readNested s.storagesOrigin a h

def current (hash : Nat → Nat) (base : Values) (s : Fields) (k : Key) : Stored :=
  (staged hash s k).getD (base k)

def restored (hash : Nat → Nat) (base : Values) (s : Fields) (k : Key) : Stored :=
  (first s k).getD (current hash base s k)

/-- A successful ordinary update. A previously unrecorded account starts
with its block origin. A slot stores its value immediately before the write.
No-op storage changes skipped by the Go loop are absent from the trace. -/
def update (hash : Nat → Nat) (base : Values) (s : Fields) (k : Key) (value : Stored) :
    Fields :=
  match k with
  | .account a => { s with
      accounts := write s.accounts (hash a) (some value)
      accountsOrigin := write s.accountsOrigin a (accountFirst (s.accountsOrigin a) (base k)) }
  | .slot a h => { s with
      storages := putNested s.storages (hash a) h (some value)
      storagesOrigin := putNested s.storagesOrigin a h (slotFirst (first s k) (current hash base s k)) }

theorem freshAccount (base : Stored) : accountFirst none base = some base := rfl

theorem keptAccount (old base : Stored) :
    accountFirst (some old) base = some old := rfl

theorem freshSlot (prev : Stored) : slotFirst none prev = some prev := rfl

theorem keptSlot (old prev : Stored) :
    slotFirst (some old) prev = some old := rfl

theorem nilRetained (v : Stored) :
    accountFirst (some none) v = some none ∧ slotFirst (some none) v = some none :=
  ⟨keptAccount _ _, keptSlot _ _⟩

theorem nestedRead (s : Nested) (a h b j : Nat) (v : Option Stored) :
    readNested (putNested s a h v) b j =
      if b = a ∧ j = h then v else readNested s b j := by
  by_cases eq : b = a
  · subst b
    cases row : s a <;> simp [putNested, readNested, write, row, emptyRows]
  · simp [putNested, readNested, unrelated, eq]

theorem updatedHere (hash : Nat → Nat) (base : Values) (s : Fields) (k : Key) (v : Stored) :
    staged hash (update hash base s k v) k = some v := by
  cases k <;> simp [staged, update, written, nestedRead]

theorem currentHere (hash : Nat → Nat) (base : Values) (s : Fields) (k : Key) (v : Stored) :
    current hash base (update hash base s k v) k = v := by
  simp [current, updatedHere]

theorem accountOrigin (hash : Nat → Nat) (base : Values) (s : Fields) (a : Nat) (v : Stored) :
    first (update hash base s (.account a) v) (.account a) =
      accountFirst (first s (.account a)) (base (.account a)) := by
  simp [update, first, written]

theorem storageOrigin (hash : Nat → Nat) (base : Values) (s : Fields) (a h : Nat) (v : Stored) :
    first (update hash base s (.slot a h) v) (.slot a h) =
      slotFirst (first s (.slot a h)) (current hash base s (.slot a h)) := by
  simp [update, first, nestedRead]

theorem oldValueStays (hash : Nat → Nat) (base : Values) (s : Fields) (k : Key)
    (v old : Stored) (seen : first s k = some old) :
    first (update hash base s k v) k = some old := by
  cases k with
  | account a => rw [accountOrigin, seen, keptAccount]
  | slot a h => rw [storageOrigin, seen, keptSlot]

theorem touched (hash : Nat → Nat) (base : Values) (s : Fields) (k : Key) (v : Stored) :
    (first (update hash base s k v) k).isSome := by
  cases e : first s k with
  | some x => rw [oldValueStays _ _ _ _ _ _ e]; rfl
  | none =>
    cases k with
    | account a => rw [accountOrigin, e, freshAccount]; rfl
    | slot a h => rw [storageOrigin, e, freshSlot]; rfl

theorem differentOrigin (hash : Nat → Nat) (base : Values) (s : Fields) (k j : Key)
    (v : Stored) (ne : j ≠ k) :
    first (update hash base s k v) j = first s j := by
  cases k <;> cases j <;> simp_all [update, first, write, nestedRead]

theorem differentStaged (hash : Nat → Nat) (base : Values) (s : Fields) (k j : Key)
    (v : Stored) (ne : j ≠ k) (separate : ∀ a b, hash a = hash b → a = b) :
    staged hash (update hash base s k v) j = staged hash s j := by
  have inj : ∀ a b, hash a = hash b ↔ a = b := fun a b => ⟨separate _ _, congrArg hash⟩
  cases k <;> cases j <;> simp_all [update, staged, write, nestedRead]

#print axioms freshAccount
#print axioms keptAccount
#print axioms freshSlot
#print axioms keptSlot
#print axioms nilRetained
#print axioms nestedRead
#print axioms updatedHere
#print axioms currentHere
#print axioms accountOrigin
#print axioms storageOrigin
#print axioms oldValueStays
#print axioms touched
#print axioms differentOrigin
#print axioms differentStaged

end Ghost.StateCopy
