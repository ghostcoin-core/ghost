import BackedInput

namespace Ghost.Opening
open Journal

structure Withdrawal where
  item : Use
  terms : Terms
  place : Location

def Withdrawal.earn (p : Withdrawal) (who : Holder) :=
  received p.terms who (.spend p.item)

def Withdrawal.reward (p : Withdrawal) := tip p.item p.terms.reference p.terms.base
def Withdrawal.consumed (p : Withdrawal) := p.terms.removed p.item
def Withdrawal.valid (K : Hash) (p : Withdrawal) :=
  Verified K p.item ∧ FeeAccepted p.item p.terms.reference p.terms.base

def active (f : Frame Notice) (a : Operation) :=
  (a.call.winner f).toList.map (fun u => Withdrawal.mk u a.terms a.call.position)

def withdrawals (f : Frame Notice) : List Operation → List Withdrawal
  | [] => []
  | a :: tail => active f a ++ withdrawals (a.call.execute f).1 tail

theorem retainedUses (f : Frame Notice) (ops : List Operation) :
    (withdrawals f ops).map Withdrawal.item = (receipts f (ops.map Operation.call)).2 := by
  induction ops generalizing f with
  | nil => rfl
  | cons a ops ih =>
    simp [withdrawals,active,receipts,ih,Function.comp_def]

theorem receivedSeries (f : Frame Notice) (ops : List Operation) (who : Holder) :
    ((withdrawals f ops).map (fun x => x.earn who)).sum =
    volume (fun o => received o who) f ops := by
  induction ops generalizing f with
  | nil => rfl
  | cons a ops ih =>
    rw [withdrawals,volume,← ih]
    cases flag : (a.call.execute f).2 <;> cases h : a.call.request <;>
      simp [active,Call.winner,h,flag,Request.use,Operation.flow,received,Withdrawal.earn]

theorem removedSeries (f : Frame Notice) (ops : List Operation) :
    ((withdrawals f ops).map Withdrawal.consumed).sum = volume retiredBy f ops := by
  induction ops generalizing f with
  | nil => rfl
  | cons a ops ih =>
    rw [withdrawals,volume,← ih]
    cases flag : (a.call.execute f).2 <;> cases h : a.call.request <;>
      simp [active,Call.winner,h,flag,Request.use,Operation.flow,retiredBy,Withdrawal.consumed]

theorem eligibleSeries {K w f xs ops}
    (checks : CallsChecked K w (ops.map Operation.call)) (cover : Covered xs f ops) :
    ∀ p ∈ withdrawals f ops, Withdrawal.valid K p := by
  induction ops generalizing f with
  | nil => simp [withdrawals]
  | cons a ops ih =>
    intro p hp
    have tail : CallsChecked K w (ops.map Operation.call) :=
      fun c mem => checks c (List.mem_cons_of_mem a.call mem)
    rw [withdrawals] at hp
    rcases List.mem_append.mp hp with first|rest
    · have check := checks a.call List.mem_cons_self
      cases flag : (a.call.execute f).2 with
      | false => simp [active,Call.winner,flag] at first
      | true =>
        have cond := (cover.1 flag).2
        cases h : a.call.request with
        | deposit => simp [active,Call.winner,h,flag,Request.use] at first
        | spend u =>
          simp only [active,Call.winner,h,flag,ite_true,Request.use,Option.toList_some,
            List.map_cons,List.map_nil,List.mem_singleton] at first
          rw [h] at cond
          have ready : CanPay (funds f) xs a.terms u := cond
          rw [first]
          exact ⟨admissionProof check flag h,ready.fees⟩
    · exact ih tail cover.2 p rest

end Ghost.Opening
#print axioms Ghost.Opening.retainedUses
#print axioms Ghost.Opening.receivedSeries
#print axioms Ghost.Opening.removedSeries
#print axioms Ghost.Opening.eligibleSeries
