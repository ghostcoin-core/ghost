import GasOutcome

namespace Ghost.GasFees

open Ghost.Opening (Holder)
open Ghost.Supply (State)

-- The signed fixture supplies the bid, addresses and expected CALL path.
-- Gas and counter at settlement are read before refundGas credits either.
structure Trial where
  offer : Offer
  funds : Nat
  pool : Nat
  intrinsic : Nat
  to : Holder
  beneficiary : Holder
  halt : Halt
  usage : Usage

structure Report where
  status : Gate
  receipt : Bool
  halt : Halt
  rate : Nat
  prepaid : Nat
  returned : Nat
  priority : Nat
  used : Nat
  refunded : Nat
  left : Nat
  pool : Nat
  balances : Nat × Nat × Nat
  nonce : Nat
  deriving DecidableEq, Repr

def initial (funds : Nat) : State :=
  ⟨fun k => if k = 0 then funds else if k = 1 then 19 else if k = 2 then 29 else 0,
    ⟨0, 0, 0⟩, [], 0⟩

def predict (t : Trial) : Report :=
  let o := t.offer
  let u := t.usage
  let before := initial t.funds
  let (s, ran) := enter o t.funds t.pool t.intrinsic
  let bought := s.status = .ok
  let final := if ran then applied before 0 t.to t.beneficiary o u t.halt
    else if bought then reserve before 0 o else before
  ⟨s.status, ran, if ran then t.halt else .success, price o, if bought then prepay o else 0,
   if ran then returnValue o u else 0, if ran then reward o u else 0,
   if ran then charged o u else 0, if ran then refund o u else 0,
   if ran then remaining o u else s.left, if ran then returnGas o u s.pool else s.pool,
   ⟨final.accounts 0, final.accounts 1, final.accounts 2⟩, if ran then 1 else 0⟩

end Ghost.GasFees
