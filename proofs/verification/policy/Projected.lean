-- Generated from the selected node by project.go.
import Slot

namespace Ghost.Escrow

def amountBound : Nat := 2^96
def nonceBound : Nat := 2^64

def encode (s : Slot) : Words where
  w0 := (s.policy % 2^160) * 2^96 + (if s.active then 1 else 0) * 2^88 + (s.nonce % 2^64) * 2^24
  w1 := (s.remaining % 2^96) * 2^160 + (s.locked % 2^96) * 2^64 + (s.height % 2^64) * 2^0
  w2 := (s.time % 2^64) * 2^192 + (s.paid % 2^96) * 2^96 + (s.recommitted % 2^96) * 2^0
  w3 := (s.debits % 2^96) * 2^160 + (s.forfeited % 2^96) * 2^64
  w4 := s.params
  w5 := s.actionTag
  w6 := s.salt
  w7 := s.instruction

def decode (w : Words) : Slot where
  policy := (w.w0 / 2^96) % 2^160
  active := decide ((w.w0 / 2^88) % 2^8 = 1)
  nonce := (w.w0 / 2^24) % 2^64
  remaining := (w.w1 / 2^160) % 2^96
  locked := (w.w1 / 2^64) % 2^96
  height := (w.w1 / 2^0) % 2^64
  time := (w.w2 / 2^192) % 2^64
  paid := (w.w2 / 2^96) % 2^96
  recommitted := (w.w2 / 2^0) % 2^96
  debits := (w.w3 / 2^160) % 2^96
  forfeited := (w.w3 / 2^64) % 2^96
  params := w.w4
  actionTag := w.w5
  salt := w.w6
  instruction := w.w7

def enabled (s : Slot) (r : Request) : Prop :=
  s.active = true ∧ r.amount s ≤ s.remaining ∧ match r with
  | .pay x => 1 ≤ x
  | .recommit x => 1 ≤ x
  | .debit nonce expected x => 0 ≤ x ∧ nonce = s.nonce ∧ expected = s.remaining ∧ s.nonce < nonceBound - 1
  | .close => True

def move (s : Slot) (r : Request) : Slot :=
  match r with
  | .pay x => {s with remaining := s.remaining-x, paid := s.paid+x}
  | .recommit x => {s with remaining := s.remaining-x, recommitted := s.recommitted+x}
  | .debit _ _ x => {s with remaining := s.remaining-x, debits := s.debits+x, nonce := s.nonce + 1}
  | .close => {s with remaining := 0, forfeited := s.forfeited + s.remaining}

def settle (s : Slot) : Slot :=
  if s.remaining = 0 then
    {s with active := false, params := 0, actionTag := 0, salt := 0, instruction := 0}
  else s

def step (s : Slot) (r : Request) := settle (move s r)

end Ghost.Escrow
