import RestoreGate

namespace Ghost.Quota

-- Projection of the shared counters under the budget mutex. Local usage
-- (validated plus retained reservations) is an input. No fairness or LRU
-- retention assumption is needed for the global upper bound.
inductive Charge where
  | rollover
  | reserveOnly
  | direct (client used : Nat)
  | validated (client used : Nat) (sameWindow : Bool)
  deriving DecidableEq

structure Window where
  total : Nat
  clients : List Nat
  deriving DecidableEq

def fresh : Window := ⟨0,[]⟩

def paid (s : Window) (i : Nat) : Window :=
  ⟨s.total+1, if i ∈ s.clients then s.clients else i::s.clients⟩

def debit (cap : Nat) (s : Window) (i : Nat) (eligible : Bool) :=
  if s.total < cap ∧ eligible then paid s i else s

def step (limit cap : Nat) (s : Window) : Charge → Window
  | .rollover => fresh
  | .reserveOnly => s
  | .direct i used => debit cap s i (decide (used < limit))
  | .validated i used same => debit cap s i (same || decide (used < limit))

def Bounded (cap : Nat) (s : Window) :=
  s.clients.Nodup ∧ s.clients.length ≤ s.total ∧ s.total ≤ cap

theorem initial (cap : Nat) : Bounded cap fresh := by simp [Bounded,fresh]

theorem increment (cap i : Nat) (s : Window) (fits : Bounded cap s)
    (free : s.total < cap) : Bounded cap (paid s i) := by
  rcases fits with ⟨nodup,used,_⟩
  by_cases member : i ∈ s.clients
  · simp [Bounded,paid,member,nodup]; omega
  · simp [Bounded,paid,member,nodup]; omega

theorem boundedDebit (cap i : Nat) (s : Window) (fits : Bounded cap s) (ok : Bool) :
    Bounded cap (debit cap s i ok) := by
  unfold debit
  split
  · rename_i yes
    exact increment cap i s fits yes.1
  · exact fits

theorem boundedStep (cap limit : Nat) (s : Window) (fits : Bounded cap s) (e : Charge) :
    Bounded cap (step limit cap s e) := by
  cases e with
  | rollover => exact initial cap
  | reserveOnly => exact fits
  | direct => exact boundedDebit _ _ _ fits _
  | validated => exact boundedDebit _ _ _ fits _

theorem boundedTrace (cap limit : Nat) (s : Window) (fits : Bounded cap s)
    (events : List Charge) : Bounded cap (events.foldl (step limit cap) s) := by
  induction events generalizing s with
  | nil => exact fits
  | cons e es ih => exact ih _ (boundedStep _ _ _ fits e)

theorem clientMap (events : List Charge) :
    let final := events.foldl (step clientCap totalCap) fresh
    final.clients.length ≤ totalCap ∧ final.total ≤ totalCap := by
  have := boundedTrace totalCap clientCap fresh (initial _) events
  exact ⟨Nat.le_trans this.2.1 this.2.2,this.2.2⟩

theorem malformed (limit cap n : Nat) (s : Window) :
    (List.replicate n Charge.reserveOnly).foldl (step limit cap) s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.foldl_cons]; exact ih

theorem fullDenies (limit cap i used : Nat) (s : Window) (atCap : cap ≤ s.total)
    (same : Bool) :
    step limit cap s (.validated i used same) = s ∧ step limit cap s (.direct i used) = s := by
  simp [step,debit,Nat.not_lt.mpr atCap]

theorem rechecks (limit cap i used : Nat) (s : Window) :
    step limit cap s (.validated i used false) = step limit cap s (.direct i used) := by rfl

theorem staleReservation (limit cap i used : Nat) (s : Window) (atCap : limit ≤ used) :
    step limit cap s (.validated i used false) = s := by
  simp [step,debit,Nat.not_lt.mpr atCap]

theorem admittedOne (limit cap i used : Nat) (s : Window) (same : Bool)
    (free : s.total < cap) (eligible : same = true ∨ used < limit) :
    (step limit cap s (.validated i used same)).total = s.total + 1 := by
  have h : (same || decide (used < limit)) = true := by simpa using eligible
  simp [step,h,debit,free,paid]

theorem resetClears (limit cap : Nat) (s : Window) :
    step limit cap s .rollover = ⟨0,[]⟩ := by rfl

end Ghost.Quota

#print axioms Ghost.Quota.initial
#print axioms Ghost.Quota.increment
#print axioms Ghost.Quota.boundedDebit
#print axioms Ghost.Quota.boundedStep
#print axioms Ghost.Quota.boundedTrace
#print axioms Ghost.Quota.clientMap
#print axioms Ghost.Quota.malformed
#print axioms Ghost.Quota.fullDenies
#print axioms Ghost.Quota.rechecks
#print axioms Ghost.Quota.staleReservation
#print axioms Ghost.Quota.admittedOne
#print axioms Ghost.Quota.resetClears
