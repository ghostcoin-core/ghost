import RetryLimits
import Std

namespace Ghost.Retry

inductive Response where
  | repriced
  | moved
  | released
  | otherError
  | wrongIdentifier
  | receipt
  deriving DecidableEq

inductive Action where
  | stop
  | settle
  | sameBytes
  | newPrice
  | newTip
  deriving DecidableEq

structure State where
  prices : Nat
  moves : Nat
  sent : Nat
  deriving DecidableEq

structure Observation where
  proofAndFeeReady : Bool
  publicMode : Bool
  sinceAnchor : Nat
  reply : Response
  elapsed : Nat
  stillCovered : Bool
  age : Nat
  deriving DecidableEq

def initial : State := ⟨0,0,0⟩

def Active (s : State) :=
  s.prices < feeLimit ∧ s.moves < movementLimit ∧ s.sent < sendsPerProof

instance (s : State) : Decidable (Active s) := by unfold Active; infer_instance

-- proofAndFeeReady means the proof and latest fee check passed. For a resend
-- the preceding movement check already supplied the latest quote.
def gate (o : Observation) :=
  o.proofAndFeeReady && (!o.publicMode || decide (o.sinceAnchor < checkpointSpan))

def movement (s : State) (o : Observation) : Action :=
  if o.elapsed ≥ movingMillis then .stop
  else if s.sent+1 ≥ sendsPerProof then
    if s.moves+1 ≥ movementLimit then .stop else .newTip
  else if !o.stillCovered then .newPrice
  else if o.age > maxRootAge ∧ s.moves+1 < movementLimit then .newTip
  else .sameBytes

def after (s : State) (o : Observation) : Action :=
  match o.reply with
  | .repriced => .newPrice
  | .otherError | .wrongIdentifier => .stop
  | .receipt => .settle
  | .released | .moved => movement s o

-- Refusal before broadcast can consume a price attempt even with no send.
def next (s : State) : Action → Option State
  | .stop | .settle => none
  | .newPrice => if s.prices+1 < feeLimit then some ⟨s.prices+1,s.moves,0⟩ else none
  | .newTip => if s.moves+1 < movementLimit then some ⟨s.prices,s.moves+1,0⟩ else none
  | .sameBytes => if s.sent+1 < sendsPerProof then some ⟨s.prices,s.moves,s.sent+1⟩ else none

def capacity (s : State) :=
  ((feeLimit-s.prices)+(movementLimit-s.moves)-1)*sendsPerProof-s.sent

variable {s t : State} {o : Observation} {a : Action}

theorem enabled (ok : gate o = true) : o.proofAndFeeReady ∧ (o.publicMode → o.sinceAnchor < 1024) := by
  simp [gate,checkpointSpan] at ok
  exact ⟨ok.1,by intro pub; simpa [pub] using ok.2⟩

theorem expiredPin (pub : o.publicMode) (expired : checkpointSpan ≤ o.sinceAnchor) :
    gate o = false := by simp [gate,pub,Nat.not_lt.mpr expired]

theorem nextValid (ok : Active s) (continueWith : next s a = some t) : Active t := by
  cases a <;> simp [next] at continueWith
  all_goals
    obtain ⟨step,rfl⟩ := continueWith
    simp only [Active] at *
    omega

theorem progress (ok : Active s) (continueWith : next s a = some t) :
    capacity t < capacity s := by
  cases a <;> simp [next] at continueWith
  all_goals
    obtain ⟨step,rfl⟩ := continueWith
    simp only [Active,capacity,feeLimit,movementLimit,sendsPerProof] at *
    omega

theorem nonempty (ok : Active s) : 0 < capacity s := by
  unfold Active at ok
  unfold capacity
  unfold sendsPerProof at *
  omega

theorem bounds (ok : Active s) :
    s.prices + s.moves + 1 ≤ 202 ∧ s.sent + 1 ≤ 5 := by
  unfold Active feeLimit movementLimit sendsPerProof at ok
  omega

theorem first : Active initial ∧ capacity initial = 1010 := by decide

theorem repeatGuard (same : after s o = .sameBytes) :
    (o.reply = .moved ∨ o.reply = .released) ∧ o.elapsed < movingMillis ∧
    s.sent+1 < sendsPerProof ∧ o.stillCovered ∧
    (o.age ≤ maxRootAge ∨ movementLimit ≤ s.moves+1) := by
  unfold after movement at same
  split at same <;> grind

theorem acceptedReceipt : after s o = .settle ↔ o.reply = .receipt := by
  unfold after movement
  split <;> grind

theorem errorFinal (failure : o.reply = .otherError ∨ o.reply = .wrongIdentifier) :
    next s (after s o) = none := by
  rcases failure with e|e <;> simp [after,e,next]

theorem resetCounter (reset : a = .newTip ∨ a = .newPrice)
    (advanced : next s a = some t) : t.sent = 0 ∧ t.prices+t.moves = s.prices+s.moves+1 := by
  rcases reset with e|e <;> simp [next,e] at advanced
  all_goals obtain ⟨_,rfl⟩ := advanced; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end Ghost.Retry

#print axioms Ghost.Retry.enabled
#print axioms Ghost.Retry.expiredPin
#print axioms Ghost.Retry.nextValid
#print axioms Ghost.Retry.progress
#print axioms Ghost.Retry.nonempty
#print axioms Ghost.Retry.bounds
#print axioms Ghost.Retry.first
#print axioms Ghost.Retry.repeatGuard
#print axioms Ghost.Retry.acceptedReceipt
#print axioms Ghost.Retry.errorFinal
#print axioms Ghost.Retry.resetCounter
