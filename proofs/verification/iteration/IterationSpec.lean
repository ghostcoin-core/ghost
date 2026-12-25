namespace Ghost.Iteration

-- A nil Go error is none. The absence of a block is separate, so an
-- empty successful reply cannot be confused with the end of iteration.
structure Decision (ε : Type) where
  error : Option ε
  bodyCalled : Bool
deriving DecidableEq, Repr

abbrev Reply (α ε : Type) := Option (α × Decision ε)

inductive Op where
  | peek
  | next
deriving DecidableEq, Repr

-- offset is Go index + 1. Zero represents the initial index of -1.
structure Cursor (ε : Type) where
  offset : Nat
  cache : List (Option ε)
  queue : List (Option ε)
deriving DecidableEq, Repr

-- Values of α identify individual blocks, including their own signing
-- context. A genesis label identifies the chain selected by the caller.
inductive Event (α ε : Type) where
  | received (block : α) (error : Option ε)
  | recover (genesis : Nat) (block : α)
  | publish (error : Option ε)
  | done
deriving DecidableEq, Repr

end Ghost.Iteration
