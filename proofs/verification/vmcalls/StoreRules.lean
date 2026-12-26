-- Generated from Ghost's SSTORE table entry, dynamic calculator and
-- StateDB counter updates.
import CallTypes

namespace Ghost.VMCalls

def sentry : Nat := 2300
def cleanSet : Nat := 20000
def coldLoad : Nat := 2100
def warmRead : Nat := 100
def cleanReset : Nat := 5000 - coldLoad
def clearCredit : Nat := cleanReset + 1900

structure StoreCharge where
  cost : Nat
  remove : Nat := 0
  add : Nat := 0
  restore : Nat := 0
  deriving DecidableEq, Repr

-- The three counter fields preserve the order of SubRefund and both
-- phases of AddRefund. No-op stores can still incur the cold charge.
def storeQuote (original current value : Nat) (warm : Bool) : StoreCharge :=
  let access := if warm then 0 else coldLoad
  if current = value then { cost := access + warmRead }
  else if original = current then
    if original = 0 then { cost := access + cleanSet }
    else { cost := access + cleanReset, add := if value = 0 then clearCredit else 0 }
  else
    let remove := if original ≠ 0 ∧ current = 0 then clearCredit else 0
    let add := if original ≠ 0 ∧ current ≠ 0 ∧ value = 0 then clearCredit else 0
    let restore := if original = value then
      if original = 0 then cleanSet - warmRead else cleanReset - warmRead
      else 0
    ⟨access + warmRead,remove,add,restore⟩

def checkStore (gas original current value : Nat) (warm : Bool) : Option StoreCharge :=
  if gas ≤ sentry then none else some (storeQuote original current value warm)

-- None represents the underflow guard. Later additions are uint64.
def StoreCharge.update (q : StoreCharge) (counter : Nat) : Option Nat :=
  if q.remove > counter then none
  else some (VMMemory.low (VMMemory.low (counter - q.remove + q.add) + q.restore))

end Ghost.VMCalls
