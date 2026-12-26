import Std

namespace Ghost.StateFinal

-- Labels preserve equality and zero. The byte-level storage boundary is
-- checked independently for arbitrary 32-byte words.
abbrev Key := Nat
abbrev Word := Nat
abbrev Writes := List (Key × Word)

inductive Backend where
  | trie
  | snapshot
  | fallback
  deriving DecidableEq, Repr

inductive Route where
  | dirty
  | pending
  | cached
  | cleared
  | snapshot
  | trie
  deriving DecidableEq, Repr

-- base is the value at the start of the block. trie is the value after
-- any intermediate root updates. In staged and first, some 0 represents
-- a present map entry with a nil encoding. none means no entry.
structure Slot where
  base : Word := 0
  trie : Word := 0
  origin : Option Word := none
  pending : Option Word := none
  dirty : Option Word := none
  staged : Option Word := none
  first : Option Word := none
  deriving DecidableEq, Repr

structure Read where
  value : Word
  route : Route
  cell : Slot
  deriving DecidableEq, Repr

structure Change where
  next : Slot
  previous : Option Word
  deriving DecidableEq, Repr

inductive Update where
  | skip
  | remove
  | store (value : Word)
  deriving DecidableEq, Repr

def start (cleared : Bool) (s : Slot) := if cleared then 0 else s.base

def committed (s : Slot) := s.pending.getD s.trie

def latest (s : Slot) := s.dirty.getD (committed s)

def ready (s : Slot) := s.origin.getD 0 = s.trie

def tracking (cleared : Bool) (s : Slot) : Prop :=
  (s.first = none ∧ s.staged = none ∧ s.trie = start cleared s) ∨
  (s.first = some (start cleared s) ∧ s.staged = some s.trie)

structure Good (cleared : Bool) (s : Slot) : Prop where
  same : ∀ v, s.origin = some v → v = s.trie
  cold : s.origin = none → s.trie = start cleared s
  pending : s.pending ≠ none → ready s
  dirty : s.dirty ≠ none → ready s
  tracked : tracking cleared s

-- Reading can warm the origin cache. A storage undo writes the saved
-- value into the dirty map even when the earlier key was clean.
structure Stable (s t : Slot) : Prop where
  base : t.base = s.base
  trie : t.trie = s.trie
  pending : t.pending = s.pending
  dirty : s.dirty ≠ none → t.dirty ≠ none
  staged : t.staged = s.staged
  first : t.first = s.first

abbrev Table := Key → Slot

def put {α : Type} (f : Key → α) (k : Key) (v : α) := fun i => if i = k then v else f i

def book (t : Table) : Key → Word := fun k => latest (t k)

def patch (base : Key → Word) (xs : Writes) : Key → Word :=
  xs.foldl (fun f x => put f x.1 x.2) base

end Ghost.StateFinal
