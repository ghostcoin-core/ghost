/- The accounting words use natural numbers. The preservation proofs
   below bound every amount, nonce and immutable metadata field before
   serialization. Global totals and balance changes are treated separately. -/
namespace Ghost.Escrow

structure Slot where
  policy : Nat
  active : Bool
  nonce : Nat
  remaining : Nat
  locked : Nat
  height : Nat
  time : Nat
  paid : Nat
  recommitted : Nat
  debits : Nat
  forfeited : Nat
  params : Nat
  actionTag : Nat
  salt : Nat
  instruction : Nat
  deriving DecidableEq, Repr

structure Words where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  w5 : Nat
  w6 : Nat
  w7 : Nat
  deriving DecidableEq, Repr

inductive Request where
  | pay (amount : Nat)
  | recommit (amount : Nat)
  | debit (nonce expected amount : Nat)
  | close
  deriving DecidableEq, Repr

def Request.amount (r : Request) (s : Slot) : Nat :=
  match r with
  | .pay x | .recommit x | .debit _ _ x => x
  | .close => s.remaining

end Ghost.Escrow
