import PriceRows
import WalletPrice

namespace Ghost.Quote

open Ghost.Bundle

def refs (c : Case) (n : Nat) := if n = start c.height then c.cur else c.prev
def kind (c : Case) := if c.gas = firstGas then Kind.coin else Kind.data
def parentLookups (c : Case) :=
  let h := c.height
  if c.paid = c.quote ∨ start h = 0 then h - start h else h - previous h

def agrees (c : Case) :=
  decide (safeHeader c.parent) && c.price == child c.parent && c.price == nextBase c.parent &&
  c.gas == units (kind c) && pageFee c.cur c.gas == c.quote &&
  c.reads == parentLookups c && c.reads ≤ 7 &&
  native (kind c) (refs c) c.height c.paid c.price == c.accepted &&
  (kind c != .coin || decide (accepted (refs c) c.height c.gas c.paid c.price) == c.accepted)

theorem recorded :
    rows.length = 78 ∧ rows.all agrees = true := by decide +kernel

def changing (n : Nat) := n + 8

theorem oldFee : accepted changing 7 firstGas (pageFee 8 firstGas) 8 ∧
    ¬accepted changing 8 firstGas (pageFee 8 firstGas) 8 := by decide

theorem atCover : accepted changing 1 firstGas (pageFee 8 firstGas) 11 ∧
    ¬accepted changing 1 firstGas (pageFee 8 firstGas) 12 := by decide

theorem futureSlot : ready changing 2 firstGas 8 ∧
    ¬ready changing 3 firstGas 8 ∧ accepted changing 3 firstGas (pageFee 8 firstGas) 8 := by decide

theorem highHeight :
    start 9007199254740987 = 9007199254740984 ∧
    previous 9007199254740987 = 9007199254740980 ∧
    remaining 9007199254740987 = 1 := by decide

theorem oddLimit : nextBase ⟨5001,5001,20000⟩ = 22501 ∧
    price 20000 = 22502 := by decide

theorem reserveLimit :
    let ref := fun _ : Nat => 8000000000
    native .coin ref 1 (pageFee 8000000000 firstGas) 8000000000 = true ∧
    native .data ref 1 (pageFee 8000000000 (units .data)) 8000000000 = false := by decide

end Ghost.Quote

#print axioms Ghost.Quote.recorded
#print axioms Ghost.Quote.oldFee
#print axioms Ghost.Quote.atCover
#print axioms Ghost.Quote.futureSlot
#print axioms Ghost.Quote.highHeight
#print axioms Ghost.Quote.oddLimit
#print axioms Ghost.Quote.reserveLimit
