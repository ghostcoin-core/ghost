import RevisionSearch
import Std

namespace Ghost.AccountJournal

abbrev Address := BitVec 160
abbrev Revision := Ghost.Rollback.Revision

-- A value distinguishes a missing map key from a present key with nil
-- account origin. Values inside the caches are opaque, stable labels.
structure Cache where
  account : Option Nat := none
  storage : Option Nat := none
  accountOrigin : Option (Option Nat) := none
  storageOrigin : Option Nat := none
  deriving Inhabited, DecidableEq, Repr

structure Object where
  balance : Nat := 0
  nonce : Nat := 0
  code : Nat := 0
  destructed : Bool := false
  created : Bool := false
  deleted : Bool := false
  origin : Option Nat := none
  deriving Inhabited, DecidableEq, Repr

-- An object retained in stateObjects can already be marked deleted.
-- The row carries the four account/storage cache slots, the first
-- destruction marker and membership of the pending and dirty sets.
structure Row where
  obj : Object := {}
  marker : Option (Option Nat) := none
  cache : Cache := {}
  pending : Bool := false
  dirty : Bool := false
  deriving Inhabited, DecidableEq, Repr

structure Values where
  rows : Address → Option Row := fun _ => none
  refund : Nat := 0

structure Ledger where
  state : Values := {}
  counts : Address → Int := fun _ => 0

inductive Entry where
  | create (a : Address)
  | reset (a : Address) (previous : Object) (marked : Bool) (saved : Cache)
  | balance (a : Address) (previous : Nat)
  | nonce (a : Address) (previous : Nat)
  | destruct (a : Address) (previous : Bool) (amount : Nat)
  | touch (a : Address)
  | refund (previous : Nat)
  deriving DecidableEq, Repr

structure Journal where
  now : Ledger := {}
  entries : List Entry := []

inductive Op where
  | make (a : Address)
  | set (a : Address) (amount : Nat)
  | add (a : Address) (amount : Nat)
  | sub (a : Address) (amount : Nat)
  | nonce (a : Address) (n : Nat)
  | destruct (a : Address)
  | restricted (a : Address)
  | refund (amount : Nat)
  deriving DecidableEq, Repr

inductive Command where
  | write (op : Op)
  | save
  | restore (id : Nat)
  | finalise (deleteEmpty : Bool)
  deriving DecidableEq, Repr

-- extra counts explicit dirty increments for the address at 3. They
-- are separate from reversible counts, even when a touch is reverted.
structure Work where
  journal : Journal := {}
  extra : Nat := 0

structure DB where
  current : Work := {}
  live : List Revision := []
  nextId : Nat := 0

def alter {α : Type} (m : Address → α) (a : Address) (x : α) : Address → α :=
  fun k => if k = a then x else m k

def Values.put (v : Values) (a : Address) (row : Option Row) : Values :=
  {v with rows := alter v.rows a row}

def Values.setObj (v : Values) (a : Address) (r : Row) (obj : Object) :=
  v.put a (some {r with obj})

def Journal.values (j : Journal) := j.now.state

def word := 2^256
def gasWord := 2^64

end Ghost.AccountJournal
