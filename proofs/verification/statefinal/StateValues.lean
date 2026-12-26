import SlotValues

namespace Ghost.StateFinal

def zeroes : Key → Word := fun _ => 0

structure Account where
  live : Bool
  cleared : Bool
  waiting : Bool
  cells : Table

-- A transaction slice for a single address. An explicit creation comes
-- first, writes follow in order, and an optional SelfDestruct comes last.
-- "touched" denotes other surviving journal dirties of this live object.
-- "empty" is the final nonce, balance and code emptiness predicate.
structure Tx where
  create : Bool := false
  writes : Writes := []
  destruct : Bool := false
  touched : Bool := false
  clearEmpty : Bool := false
  empty : Bool := false
  reverted : Bool := false
  deriving DecidableEq, Repr

inductive Step where
  | tx (tx : Tx)
  | root
  | commit
  deriving DecidableEq, Repr

structure View where
  live : Bool
  values : Key → Word

def view (a : Account) : View := ⟨a.live,book a.cells⟩

def agrees (base : Key → Word) (xs : Writes) : Bool :=
  xs.all (fun x => base x.1 == x.2)

-- Independent specification over a single value per key. A no-op-only
-- list is precisely a list in which all writes agree with the old map.
def expected (v : View) (tx : Tx) : View :=
  let created := tx.create || (!v.live && !tx.writes.isEmpty)
  let base := if tx.create then zeroes else v.values
  let dirty := created || tx.destruct || tx.touched || !agrees base tx.writes
  if tx.reverted then v
  else if tx.destruct || (dirty && tx.clearEmpty && tx.empty) then ⟨false,zeroes⟩
  else ⟨created || v.live,patch base tx.writes⟩

def expectedStep (v : View) : Step → View
  | .tx tx => expected v tx
  | .root | .commit => v

end Ghost.StateFinal
