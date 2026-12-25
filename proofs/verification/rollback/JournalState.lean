/- Observable values within one StateDB execution epoch. Address, slot, code
   and value labels preserve equality. They do not model pointer identity or
   the layout of the storage caches. -/
namespace Ghost.Rollback

def put {α β : Type} [DecidableEq α] (m : α → β) (k : α) (x : β) : α → β :=
  fun q => if q = k then x else m q

structure Account where
  balance : Nat := 0
  nonce : Nat := 0
  code : Nat := 0
  destroyed : Bool := false
  storage : Nat → Nat := fun _ => 0

structure View where
  objects : Nat → Option Account := fun _ => none
  transient : Nat × Nat → Nat := fun _ => 0
  refund : Nat := 0
  logs : Nat → List (Nat × Nat) := fun _ => []
  logSize : Nat := 0
  preimages : Nat → Option Nat := fun _ => none
  warm : Nat → Bool := fun _ => false
  slots : Nat × Nat → Bool := fun _ => false

def View.set (v : View) (a : Nat) (x : Option Account) : View :=
  { v with objects := put v.objects a x }

def View.modify (v : View) (a : Nat) (f : Account → Account) : View :=
  v.set a ((v.objects a).map f)

-- One constructor per journalEntry implementation. A reset stores the
-- previous observable object, irrespective of its internal cache status.
inductive Entry where
  | createObjectChange (a : Nat)
  | resetObjectChange (a : Nat) (old : Account)
  | selfDestructChange (a : Nat) (flag : Bool) (balance : Nat)
  | balanceChange (a prev : Nat)
  | nonceChange (a prev : Nat)
  | storageChange (a k prev : Nat)
  | codeChange (a prev : Nat)
  | refundChange (prev : Nat)
  | addLogChange (tx : Nat)
  | addPreimageChange (key : Nat)
  | touchChange (a : Nat)
  | accessListAddAccountChange (a : Nat)
  | accessListAddSlotChange (a k : Nat)
  | transientStorageChange (a k prev : Nat)

-- The effects at a single journal append site. A higher-level action may
-- generate several edits, e.g. account creation followed by a balance write.
inductive Edit where
  | create (a : Nat)
  | destruct (a : Nat)
  | balance (a amount : Nat)
  | nonce (a n : Nat)
  | storage (a k value : Nat)
  | code (a value : Nat)
  | refund (value : Nat)
  | log (tx data : Nat)
  | preimage (hash data : Nat)
  | touch (a : Nat)
  | address (a : Nat)
  | slot (a k : Nat)
  | transient (a k value : Nat)

def accountEdit (v : View) (a : Nat) (f : Account → Entry × Account) :
    Option (Entry × View) :=
  (v.objects a).map fun obj =>
    let (e, updated) := f obj
    (e, v.set a (some updated))

def change (v : View) : Edit → Option (Entry × View)
  | .create a =>
    match v.objects a with
    | none => some (.createObjectChange a, v.set a (some {}))
    | some obj => some (.resetObjectChange a obj, v.set a (some { balance := obj.balance }))
  | .destruct a => accountEdit v a fun obj =>
    (.selfDestructChange a obj.destroyed obj.balance, { obj with destroyed := true, balance := 0 })
  | .balance a x => accountEdit v a fun obj =>
    (.balanceChange a obj.balance, { obj with balance := x })
  | .nonce a n => accountEdit v a fun obj =>
    (.nonceChange a obj.nonce, { obj with nonce := n })
  | .storage a k x =>
    if ((v.objects a).getD {}).storage k = x then none else
    accountEdit v a fun obj =>
      (.storageChange a k (obj.storage k), { obj with storage := put obj.storage k x })
  | .code a x => accountEdit v a fun obj =>
    (.codeChange a obj.code, { obj with code := x })
  | .refund x => some (.refundChange v.refund, { v with refund := x })
  | .log tx data => some (.addLogChange tx,
    { v with logs := put v.logs tx (v.logs tx ++ [(v.logSize, data)]), logSize := v.logSize + 1 })
  | .preimage k x =>
    if (v.preimages k).isSome then none else
    some (.addPreimageChange k, { v with preimages := put v.preimages k (some x) })
  | .touch a => some (.touchChange a, v)
  | .address a =>
    if v.warm a then none else
    some (.accessListAddAccountChange a, { v with warm := put v.warm a true })
  | .slot a k =>
    if v.slots (a, k) then none else
    some (.accessListAddSlotChange a k, { v with slots := put v.slots (a, k) true })
  | .transient a k x =>
    if v.transient (a, k) = x then none else
    some (.transientStorageChange a k (v.transient (a, k)),
      { v with transient := put v.transient (a, k) x })

-- Counts of zero stand for missing entries in the Go map. Signed values
-- let a decrement below zero remain distinguishable from deleting at zero.
structure Ledger where
  view : View := {}
  dirties : Nat → Int := fun _ => 0

structure Journal where
  ledger : Ledger := {}
  entries : List Entry := []

structure Revision where
  id : Nat
  journalIndex : Nat
  deriving Inhabited, DecidableEq

structure Database where
  journal : Journal := {}
  validRevisions : List Revision := []
  nextRevisionId : Nat := 0

end Ghost.Rollback
