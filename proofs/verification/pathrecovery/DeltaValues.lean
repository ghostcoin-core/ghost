import HistoryValues

namespace Ghost.PathRecovery

-- The empty byte slice is the absence marker. An account that is present
-- has a nonempty slim encoding. The storage view is keyed by slot hashes.
abbrev Storage := Key → Blob
def emptyStorage : Storage := fun _ => []

structure Account where
  slim : Blob
  slots : Storage

abbrev Image := Address → Option Account

def payload : Option Account → Blob
  | none => []
  | some a => a.slim

def contents : Option Account → Storage
  | none => emptyStorage
  | some a => a.slots

def put {α : Type} (f : Nat → α) (k : Nat) (value : α) := fun i => if i = k then value else f i

-- A deterministic interface to successful trie operations. Only forward
-- computation and comparison of the resulting root labels is used.
structure Operations where
  decode : Blob → Option Root
  storage : Storage → Root
  world : Image → Root

def valid (op : Operations) (p : Image) : Prop :=
  ∀ addr a, p addr = some a → a.slim ≠ [] ∧ op.decode a.slim = some (op.storage a.slots)

structure SlotDelta (parent post : Storage) (xs : List Slot) : Prop where
  supplied : ∀ s ∈ xs, s.old = parent s.key
  omitted : ∀ k, k ∉ xs.map Slot.key → post k = parent k

structure RowDelta (parent post : Option Account) (e : Entry) : Prop where
  account : e.old = payload parent
  present : parent = none → post ≠ none
  storage : SlotDelta (contents parent) (contents post) e.slots

structure Delta (parent post : Image) (xs : List Entry) : Prop where
  supplied : ∀ e ∈ xs, RowDelta (parent e.address) (post e.address) e
  omitted : ∀ a, a ∉ xs.map Entry.address → post a = parent a

-- Map iteration may independently reorder the accounts and the slots of
-- each account. The underlying entries and ownership are unchanged.
def reindex (order : Entry → List Slot) (e : Entry) := {e with slots := order e}

def Iteration (xs ys : List Entry) : Prop :=
  ∃ (accounts : List Entry) (slots : Entry → List Slot),
    accounts.Perm xs ∧ (∀ e ∈ accounts, (slots e).Perm e.slots) ∧ ys = accounts.map (reindex slots)

inductive Error where
  | malformed | missing | unexpected | clear | storage | world
  | head | incomplete | zero | missingHistory | unrecoverable
  deriving DecidableEq, Repr

structure Disk where
  id : Nat
  root : Root
  state : Image

end Ghost.PathRecovery
