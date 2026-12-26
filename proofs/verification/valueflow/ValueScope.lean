import ValueChain

namespace Ghost.ValueFlow

open Ghost.Opening (Holder)
open Ghost.TotalWords (Posting words)

def named (xs : List Holder) : Op → Prop
  | .add a _ | .sub a _ => a ∈ xs
  | .post _ => True

def covered (xs : List Holder) (ps : List Op) := ∀ x ∈ ps, named xs x

variable {xs ys : List Holder} {ps qs : List Op}

theorem coveredAppend (left : covered xs ps) (right : covered xs qs) :
    covered xs (ps ++ qs) := by
  intro x mem
  rcases List.mem_append.mp mem with h | h
  · exact left _ h
  · exact right _ h

theorem extended (h : covered xs ps) (more : ∀ x ∈ xs, x ∈ ys) : covered ys ps := by
  intro x mem
  have ok := h x mem
  cases x with
  | add | sub => exact more _ ok
  | post => trivial

theorem countersCovered (xs : List Holder) (ps : List Posting) : covered xs (counters ps) := by
  intro x mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  trivial

theorem depositCovered {payer : Holder} (inside : payer ∈ xs) (order : Bool) (n : Nat) :
    covered xs (deposit order payer n) := by
  cases order <;> simp [deposit,covered,named,inside]

theorem operationCovered {a : Opening.Operation} {f : Journal.Frame Opening.Notice}
    (ok : a.ready f xs) : covered xs (retained a f) := by
  unfold retained
  split
  · rename_i success
    have can := (ok success).2
    cases h : a.call.request with
    | deposit k d =>
      rw [h] at can
      exact depositCovered (show Opening.CanLock _ _ _ _ from can).owner true _
    | spend u =>
      rw [h] at can
      have allow : Opening.CanPay _ _ _ _ := can
      unfold ordinary payment
      cases choice : u.kind <;> simp_all only [List.nil_append,List.cons_append]
      · simp [covered,named,allow.recipient,allow.beneficiary]
      · simp [covered,named,allow.beneficiary]
  · simp [covered]

theorem batchCovered {f ops} (ok : Opening.Covered xs f ops) : covered xs (batch f ops) := by
  induction ops generalizing f with
  | nil => simp [batch,covered]
  | cons a rest ih => exact coveredAppend (operationCovered ok.1) (ih ok.2)

theorem postedCovered {s t} (p : Posted xs s ps t) : covered xs ps := by
  cases p with
  | ordinary _ cov => exact batchCovered cov
  | deposit src _ _ => exact depositCovered src true _
  | lock => exact countersCovered _ _
  | slot _ _ inside d =>
    apply coveredAppend (countersCovered _ _)
    cases d <;> simp [disbursement,Escrow.Action.request,covered,named,inside]
  | fee dest _ _ => simp [charge,covered,named,dest]
  | transfer src dest _ _ => simp [send,covered,named,src,dest]
  | discarded => simp [covered]

theorem programCovered {s t} (p : Program xs s ps t) : covered xs ps := by
  induction p with
  | done => simp [covered]
  | more first _ ih => exact coveredAppend (postedCovered first) ih

theorem blockCovered {s t} (p : Block xs s ps t) : covered xs ps := by
  induction p with
  | unmetered h => exact programCovered h
  | release recipient producer _ _ => simp [nodeCoinOut,covered,named,recipient,producer]
  | paid src dest _ _ inner =>
    apply coveredAppend
    · simp [purchase,covered,named,src]
    · exact coveredAppend (programCovered inner) (by simp [refund,covered,named,src,dest])
  | join _ _ ih jh => exact coveredAppend ih jh

theorem chainCovered {p start n s} (path : Chain p xs start n ps s) : covered xs ps := by
  induction path with
  | origin => simp [covered]
  | append _ _ block inside ih =>
    exact coveredAppend ih (coveredAppend (blockCovered block) (by simp [covered,named,inside]))

#print axioms coveredAppend
#print axioms extended
#print axioms countersCovered
#print axioms depositCovered
#print axioms operationCovered
#print axioms batchCovered
#print axioms postedCovered
#print axioms programCovered
#print axioms blockCovered
#print axioms chainCovered

end Ghost.ValueFlow
