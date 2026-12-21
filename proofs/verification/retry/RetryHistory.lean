import RetryStep

namespace Ghost.Retry

inductive Event where
  | expire
  | done
  | response (o : Observation)
  deriving DecidableEq

structure Dispatch where
  proof : Nat
  index : Nat
  check : Observation
  deriving DecidableEq

def action (s : State) : Event → Action
  | .done => .stop
  | .expire => .newPrice
  | .response o => if gate o then after s o else .stop

def output (s : State) : Event → List Dispatch
  | .response o => if gate o then [⟨s.prices+s.moves,s.sent,o⟩] else []
  | _ => []

def transmissions (s : State) : List Event → List Dispatch
  | [] => []
  | e :: rest => output s e ++ match next s (action s e) with
    | none => []
    | some t => transmissions t rest

def rank (s : State) := (s.prices+s.moves)*sendsPerProof+s.sent
def number (d : Dispatch) := d.proof*sendsPerProof+d.index

variable {s t : State} {e : Event} {d : Dispatch} {a : Action} {xs : List Event}

theorem outputOne (s : State) (e : Event) : (output s e).length ≤ 1 := by
  cases e <;> simp [output] <;> split <;> simp

theorem outputShape (hit : d ∈ output s e) :
    number d = rank s ∧ d.proof = s.prices+s.moves ∧ d.index = s.sent ∧ gate d.check = true := by
  cases e <;> simp [output] at hit
  obtain ⟨ready,rfl⟩ := hit
  exact ⟨rfl,rfl,rfl,ready⟩

theorem increases (ok : Active s) (advance : next s a = some t) : rank s < rank t := by
  cases a <;> simp [next] at advance
  all_goals
    obtain ⟨_,rfl⟩ := advance
    simp only [Active,rank,sendsPerProof] at *
    omega

theorem bound (s : State) (ok : Active s) (xs : List Event) :
    (transmissions s xs).length ≤ capacity s := by
  induction xs generalizing s with
  | nil => exact Nat.zero_le _
  | cons e rest ih =>
    have one := outputOne s e
    rw [transmissions,List.length_append]
    cases h : next s (action s e) with
    | none =>
      have := nonempty ok
      simp
      omega
    | some t =>
      have := ih t (nextValid ok h)
      have less := progress ok h
      simp only
      omega

theorem properties (ok : Active s) (mem : d ∈ transmissions s xs) :
    rank s ≤ number d ∧ d.proof < 202 ∧ d.index < 5 ∧
    d.check.proofAndFeeReady ∧ (d.check.publicMode → d.check.sinceAnchor < 1024) := by
  induction xs generalizing s with
  | nil => contradiction
  | cons e rest ih =>
    rw [transmissions,List.mem_append] at mem
    rcases mem with firstHit | later
    · obtain ⟨pos,index,n,check⟩ := outputShape firstHit
      have limits := bounds ok
      exact ⟨by omega,by omega,by omega,enabled check⟩
    · cases h : next s (action s e) with
      | none => simp [h] at later
      | some t =>
        simp only [h] at later
        have afterStep := ih (nextValid ok h) later
        exact ⟨Nat.le_trans (Nat.le_of_lt (increases ok h)) afterStep.1,afterStep.2⟩

theorem ordered (s : State) (ok : Active s) (xs : List Event) :
    (transmissions s xs).Pairwise (fun a b => number a < number b) := by
  induction xs generalizing s with
  | nil => exact List.Pairwise.nil
  | cons e rest ih =>
    rw [transmissions,List.pairwise_append]
    have thisOne : (output s e).Pairwise (fun a b => number a < number b) := by
      cases e <;> simp [output]
      split <;> simp
    refine ⟨thisOne,?_⟩
    cases h : next s (action s e) with
    | none => simp
    | some t =>
      refine ⟨ih t (nextValid ok h),?_⟩
      intro a ha b hb
      have firstAt := (outputShape ha).1
      have later := (properties (xs := rest) (nextValid ok h) hb).1
      have inc := increases ok h
      omega

theorem samePosition {x y : Dispatch} (idx : x.proof = y.proof) (ix : x.index = y.index) :
    number x = number y := by simp [number,idx,ix]

theorem limited (xs : List Event) :
    (transmissions initial xs).length ≤ 1010 := by
  rw [←first.2]
  exact bound initial first.1 xs

theorem expired (s : State) (xs : List Event) {o : Observation}
    (pub : o.publicMode) (stale : checkpointSpan ≤ o.sinceAnchor) :
    transmissions s (.response o :: xs) = [] := by
  simp [transmissions,output,action,expiredPin pub stale,next]

theorem finalReceipt (s : State) (xs : List Event) {o : Observation}
    (allowed : gate o = true) (got : o.reply = .receipt) :
    transmissions s (.response o :: xs) = [⟨s.prices+s.moves,s.sent,o⟩] := by
  simp [transmissions,output,action,allowed,after,got,next]

end Ghost.Retry

#print axioms Ghost.Retry.outputOne
#print axioms Ghost.Retry.outputShape
#print axioms Ghost.Retry.increases
#print axioms Ghost.Retry.bound
#print axioms Ghost.Retry.properties
#print axioms Ghost.Retry.ordered
#print axioms Ghost.Retry.samePosition
#print axioms Ghost.Retry.limited
#print axioms Ghost.Retry.expired
#print axioms Ghost.Retry.finalReceipt
