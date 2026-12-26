import AccountObserved
import AccountPayments

namespace Ghost.AccountJournal

theorem compiledJournal :
    observed.map (fun t => t.steps.length) = [19,16,16,10,14] ∧
    observed.all compareTrial = true := by decide

-- Each failed attempt is a stale identifier recovered by the overlay.
theorem compiledStale :
    (observed.flatMap Trial.steps).filterMap
      (fun p => if p.2.accepted then none else some p.1) =
      [.restore 2,.restore 3,.restore 0,.restore 0] := by decide

theorem compiledPayments :
    observedCalls.map (fun t => t.samples.length) = [9,10,7,9,9,10,11,11] ∧
    observedCalls.all compareCall = true := by decide

-- All three contracts clear the same occupied storage slot. Only normal
-- return keeps its refund. The exceptional halt charges the full limit.
theorem compiledClear :
    (observedCalls.drop 5).map (fun t => (t.halt,t.extras,t.measured.counter,t.refunded,t.used)) =
      [(.success,[.refund 4800],4800,4800,83950),
       (.reverted,[.refund 4800],0,0,88756),
       (.exceptional,[.refund 4800],0,0,200000)] := by decide

end Ghost.AccountJournal

#print axioms Ghost.AccountJournal.compiledJournal
#print axioms Ghost.AccountJournal.compiledStale
#print axioms Ghost.AccountJournal.compiledPayments
#print axioms Ghost.AccountJournal.compiledClear
