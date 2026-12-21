import RetainedRows
import SupplyEquation

namespace Ghost.Supply

open Ghost.Opening (Holder Wallets nodeReserve)
open Ghost.Emission (implementation)
open Ghost.Escrow (Slot Action Request step post)
open Observed

set_option synthInstance.maxSize 512
set_option maxRecDepth 8192

def sender : Holder := BitVec.ofNat 160 (0x77 * 2^152)
def producer : Holder := BitVec.ofNat 160 (0x88 * 2^152)
def holders := [sender, producer]
def wallets : Wallets := fun a => if a = sender then nodeReserve + 1000 else 0
def underKey := 2^248

def lockedSlot : Slot :=
  ⟨0x9152223381943abcde15171819aabbccddeef010, true, 0, 1000, 1000, 2, 200,
    0, 0, 0, 0, 0, 0, 0, 0⟩

def request : Action := ⟨0, 875, 15, 7, 8⟩
def blockOne := payMiner
  (privateDeposit (privateDeposit (genesis wallets) sender 1000) sender nodeReserve)
  producer (implementation .fast 1)

def opened := replacePool blockOne (Escrow.enter blockOne.pool lockedSlot)
  [⟨underKey, Escrow.initial lockedSlot⟩]

def update (s : State) (v : Slot) (r : Request) (credit loss : Nat) :=
  disburse s (post s.pool v r) [⟨underKey, step v r⟩] producer credit loss

def first := update opened lockedSlot (.pay 125) 125 0
def afterPay := step lockedSlot (.pay 125)
def charged := update first afterPay request.request 8 7
def afterFee := step afterPay request.request

def finish (s : State) := payMiner s producer (implementation .fast 2)
def returned := finish (update charged afterFee (.recommit 860) 0 0)
def closed := finish (update first afterPay .close 0 875)

def row (s : State) : Row :=
  let slot := s.slots.head?
  (s.accounts sender, s.accounts producer, s.pool.incoming, s.pool.outgoing,
    s.pool.held, ((slot.map fun e => e.slot.remaining).getD 0),
    ((slot.map fun e => e.slot.nonce).getD 0))

theorem valuesStart :
    row (genesis wallets) = initial ∧ row blockOne = committed ∧ row first = partialPay := by
  decide

theorem valuesEnd :
    row charged = settlement ∧ row returned = replaced ∧ row charged = innerFailure ∧
    row first = discarded ∧ row closed = forfeited ∧ row closed = reloaded := by
  decide

end Ghost.Supply

#print axioms Ghost.Supply.valuesStart
#print axioms Ghost.Supply.valuesEnd
