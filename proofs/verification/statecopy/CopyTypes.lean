namespace Ghost.StateCopy

/-- A missing key and a key mapped to a nil slice have different meanings. -/
abbrev Stored := Option (List UInt8)
abbrev Rows (α : Type) := Nat → Option α
abbrev Flat := Rows Stored
abbrev Nested := Rows Flat

def emptyRows {α : Type} : Rows α := fun _ => none

def write {α : Type} (rows : Rows α) (k : Nat) (v : Option α) : Rows α :=
  fun j => if j = k then v else rows j

/-- Iterate over stable map entries in an unspecified order. -/
def fill {α : Type} (src : Rows α) (order : List Nat) (dst : Rows α) : Rows α :=
  order.foldl (fun result k => write result k (src k)) dst

def Covers {α : Type} (src : Rows α) (order : List Nat) :=
  ∀ k v, src k = some v → k ∈ order

structure Traversal where
  owners : List Nat
  slots : Nat → List Nat

def NestedCovers (src : Nested) (order : Traversal) :=
  Covers src order.owners ∧ ∀ k v, src k = some v → Covers v (order.slots k)

/-- The four maps have distinct key spaces. Natural numbers are equality
labels within each space. In particular, origin maps use raw addresses,
while the current maps use address hashes. Both use hashed slot keys. -/
structure Fields where
  accounts : Flat := emptyRows
  storages : Nested := emptyRows
  accountsOrigin : Flat := emptyRows
  storagesOrigin : Nested := emptyRows

structure Orders where
  accounts : List Nat
  storages : Traversal
  accountsOrigin : List Nat
  storagesOrigin : Traversal

def Visits (s : Fields) (o : Orders) :=
  Covers s.accounts o.accounts ∧ NestedCovers s.storages o.storages ∧
  Covers s.accountsOrigin o.accountsOrigin ∧ NestedCovers s.storagesOrigin o.storagesOrigin

/-- A Go slice copy writes the common prefix, leaving any tail intact. -/
def copyInto (dst src : List UInt8) : List UInt8 :=
  src.take dst.length ++ dst.drop src.length

end Ghost.StateCopy
