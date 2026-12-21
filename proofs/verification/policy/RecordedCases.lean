import Recorded

namespace Ghost.Escrow

open Observed

def issued : Slot where
  policy := 0x9152223381943abcde15171819aabbccddeef010
  active := true
  nonce := 0
  remaining := 1000
  locked := 1000
  height := 27
  time := 1900000000
  paid := 0
  recommitted := 0
  debits := 0
  forfeited := 0
  params := 0x82 * 2^248
  actionTag := 0x33 * 2^248
  salt := 0x54 * 2^248
  instruction := 0x65 * 2^248

def payment := Request.pay 125
def charge : Action := ⟨0,875,15,0,15⟩
def cancel := Request.recommit 860

theorem exampleStart : Valid issued ∧ encode issued = start ∧
    enter ⟨1000,0,0⟩ issued = startBook ∧ startCredits = (0,0) := by
  refine ⟨?_,by decide +kernel,by decide +kernel,by decide +kernel⟩
  exact opened (s := issued) (by decide +kernel) (by unfold Fits; decide +kernel)

theorem exampleCharge : Checked (decode distributed) charge := by
  constructor
  · simp only [enabled,charge,Action.request]
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem examplePaths :
    encode (step issued payment) = distributed ∧
    post startBook issued payment = distributedBook ∧ distributedCredits = (125,0) ∧
    encode (step (decode distributed) charge.request) = settled ∧
    post distributedBook (decode distributed) charge.request = settledBook ∧
    settledCredits = (125,15) ∧
    encode (step (decode settled) cancel) = cancelled ∧
    post settledBook (decode settled) cancel = cancelledBook ∧
    cancelledCredits = (125,15) := by
  decide +kernel

theorem exampleRollback :
    encode (keep (decode distributed) charge (decode cancelled) .reverted) = Observed.failedCall ∧
    failedCallBook = settledBook ∧ failedCallCredits = settledCredits ∧
    encode (keep (decode distributed) charge (decode cancelled) .discarded) = rolledBack ∧
    rolledBackBook = distributedBook ∧ rolledBackCredits = distributedCredits ∧
    closed = persisted ∧ closedBook = persistedBook ∧ closedCredits = persistedCredits := by
  decide +kernel

theorem exampleClose :
    let previous := step (decode distributed) (.recommit 700)
    let b := post distributedBook (decode distributed) (.recommit 700)
    encode (step previous .close) = closed ∧
    post b previous .close = closedBook ∧ (decode closed).forfeited = 175 ∧
    closedCredits = (125,0) := by
  decide +kernel

theorem exampleLedger :
    Ledger issued startBook [payment,charge.request,cancel] (decode cancelled) cancelledBook := by
  have finish : decode cancelled = step (step (step issued payment) charge.request) cancel :=
    by decide +kernel
  have totals : cancelledBook = post
      (post (post startBook issued payment) (step issued payment) charge.request)
      (step (step issued payment) charge.request) cancel := by decide +kernel
  rw [finish,totals]
  refine .more ?_ ?_ ?_ (.more ?_ ?_ ?_ (.more ?_ ?_ ?_ (.done ..)))
  all_goals simp only [enabled,charge,Action.request,payment,cancel] <;> decide +kernel

theorem exampleValue :
    (decode cancelled).remaining = 0 ∧
    (decode cancelled).paid + (decode cancelled).recommitted + (decode cancelled).debits = 1000 ∧
    (decode cancelled).nonce = 1 ∧
    (decode cancelled).active = false ∧
    cancelledBook.incoming = 1860 ∧ cancelledBook.held = 0 := by
  decide +kernel

theorem largestAmount :
    (decode maximum).locked = amountBound-1 ∧
    encode (step (decode maximum) (.pay (amountBound-1))) = maximumPaid ∧
    post maximumBook (decode maximum) (.pay (amountBound-1)) = maximumPaidBook ∧
    (decode maximumPaid).active = false ∧
    maximumPaidCredits = (125 + (amountBound-1),0) := by
  decide +kernel

end Ghost.Escrow

#print axioms Ghost.Escrow.exampleStart
#print axioms Ghost.Escrow.exampleCharge
#print axioms Ghost.Escrow.examplePaths
#print axioms Ghost.Escrow.exampleRollback
#print axioms Ghost.Escrow.exampleClose
#print axioms Ghost.Escrow.exampleLedger
#print axioms Ghost.Escrow.exampleValue
#print axioms Ghost.Escrow.largestAmount
