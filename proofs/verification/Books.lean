import Reconcile

namespace Ghost.Opening
open Journal

def Covered (xs : List Holder) (f : Frame Notice) : List Operation → Prop
  | [] => True
  | a :: rest => a.ready f xs ∧ Covered xs (a.call.execute f).1 rest

def volume (which : Terms → Request → Nat) (f : Frame Notice) : List Operation → Nat
  | [] => 0
  | a :: rest => a.flow f which + volume which (a.call.execute f).1 rest

def lastFrame (f : Frame Notice) (ops : List Operation) :=
  (receipts f (ops.map Operation.call)).1

theorem coveredHistory {K w f xs ops r}
    (checks : CallsChecked K w (ops.map Operation.call))
    (start : Backed (funds f) xs r) (cover : Covered xs f ops) :
    Changes K ((funds f).book xs r)
      ((funds (lastFrame f ops)).book xs (r + volume retiredBy f ops)) := by
  induction ops generalizing f r with
  | nil => exact Changes.unchanged _
  | cons a rest ih =>
    have head := checks a.call List.mem_cons_self
    have tail : CallsChecked K w (rest.map Operation.call) :=
      fun c mem => checks c (List.mem_cons_of_mem a.call mem)
    have one := oneStep head start cover.1
    have both := Changes.together one.1 (ih tail one.2 cover.2)
    rw [volume,← Nat.add_assoc]
    exact both

theorem allAccounts {K w f xs ops r}
    (checks : CallsChecked K w (ops.map Operation.call))
    (start : Backed (funds f) xs r) (cover : Covered xs f ops) (who : Holder) :
    (funds (lastFrame f ops)).accounts who + volume (fun o => contributed o who) f ops =
    (funds f).accounts who + volume (fun o => received o who) f ops := by
  induction ops generalizing f r with
  | nil => rfl
  | cons a rest ih =>
    have head := checks a.call List.mem_cons_self
    have tail : CallsChecked K w (rest.map Operation.call) :=
      fun c mem => checks c (List.mem_cons_of_mem a.call mem)
    have one := oneAccount head start cover.1 who
    have all := ih tail (oneStep head start cover.1).2 cover.2
    rw [volume,volume]
    rw [show lastFrame f (a::rest) = lastFrame (a.call.execute f).1 rest from rfl]
    omega

theorem commonBook {K w f xs ops r}
    (checks : CallsChecked K w (ops.map Operation.call))
    (start : Backed (funds f) xs r) (cover : Covered xs f ops) :
    let final := (funds (lastFrame f ops)).book xs (r + volume retiredBy f ops)
    final.valid ∧ final.stock = ((funds f).book xs r).stock :=
  sharedBalance start.valid (coveredHistory checks start cover)

def inflow (o : Terms) : Request → Nat
  | .deposit k _ => o.locked k
  | .spend _ => 0

def outflow (_ : Terms) : Request → Nat
  | .deposit .. => 0
  | .spend u => u.debit

theorem counterStep {K w f xs a r} (ok : Call.Checked K w (Operation.call a))
    (h : Backed (funds f) xs r) (agrees : a.ready f xs) :
    let m := funds (a.call.execute f).1
    m.incoming = (funds f).incoming + a.flow f inflow ∧
    m.outgoing = (funds f).outgoing + a.flow f outflow := by
  unfold Operation.flow
  cases flag : (a.call.execute f).2 with
  | false => rw [rejectedFunds flag]; exact ⟨rfl,rfl⟩
  | true =>
    rw [(oneLedger ok h agrees flag).1]
    cases a.call.request <;> exact ⟨rfl,rfl⟩

theorem counterHistory {K w f xs ops r}
    (checks : CallsChecked K w (ops.map Operation.call))
    (start : Backed (funds f) xs r) (cover : Covered xs f ops) :
    let final := funds (lastFrame f ops)
    final.incoming = (funds f).incoming + volume inflow f ops ∧
    final.outgoing = (funds f).outgoing + volume outflow f ops := by
  induction ops generalizing f r with
  | nil => exact ⟨rfl,rfl⟩
  | cons a rest ih =>
    have head := checks a.call List.mem_cons_self
    have tail : CallsChecked K w (rest.map Operation.call) :=
      fun c mem => checks c (List.mem_cons_of_mem a.call mem)
    have one := counterStep head start cover.1
    have all := ih tail (oneStep head start cover.1).2 cover.2
    rw [show lastFrame f (a::rest) = lastFrame (a.call.execute f).1 rest from rfl]
    simp only [all.1,all.2,one.1,one.2,volume,Nat.add_assoc,and_self]

theorem outgoingReceipts (f : Frame Notice) (ops : List Operation) :
    volume outflow f ops = ((receipts f (ops.map Operation.call)).2.map Use.debit).sum := by
  induction ops generalizing f with
  | nil => rfl
  | cons a ops ih =>
    simp only [volume,List.map_cons,receipts,Call.winner,List.map_append,
      Operation.flow,ih]
    cases flag : (a.call.execute f).2 <;> cases a.call.request <;>
      simp [outflow,Request.use]

theorem hiddenAccount {K w f xs ops r}
    (checks : CallsChecked K w (ops.map Operation.call))
    (start : Backed (funds f) xs r) (cover : Covered xs f ops) :
    let final := funds (lastFrame f ops)
    let charges := ((receipts f (ops.map Operation.call)).2.map Use.debit).sum
    final.incoming - final.outgoing + charges =
    (funds f).incoming - (funds f).outgoing + volume inflow f ops := by
  have history := counterHistory checks start cover
  have left := start.valid.1
  have right := (commonBook checks start cover).1.1
  simp only [Money.book] at left right
  rw [← outgoingReceipts]
  omega

end Ghost.Opening
#print axioms Ghost.Opening.coveredHistory
#print axioms Ghost.Opening.allAccounts
#print axioms Ghost.Opening.commonBook
#print axioms Ghost.Opening.counterStep
#print axioms Ghost.Opening.counterHistory
#print axioms Ghost.Opening.outgoingReceipts
#print axioms Ghost.Opening.hiddenAccount
