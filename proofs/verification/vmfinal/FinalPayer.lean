import FinalContinuity

namespace Ghost.VMFinal

open Ghost.VMCalls (Work copyRun nestedScopes)
open Ghost.StateFinal (Backend Table)
open Ghost.Rollback (Reference Database project applyEdit record change accountEdit dirtied put)
open Ghost.VMSiblings (Env Batch)

-- The enclosing transaction buys gas and increments the nonce before
-- entering the VM. Repayment and beneficiary credits happen afterwards.
-- Prove isolation for any amounts on separate, existing accounts.
def external (owner : Nat) : Work → Bool
  | .skip => true
  | .edit (.balance a _) | .edit (.nonce a _) | .edit (.touch a) => a != owner
  | .pair x y => external owner x && external owner y
  | _ => false

structure Kept (a : Nat) (r t : Reference) : Prop where
  object : (VMFlow.view t).objects a = (VMFlow.view r).objects a
  count : t.current.ledger.dirties a = r.current.ledger.dirties a
  entries : logged a t = logged a r

variable {a : Nat} {r t u : Reference} {w : Work} {p : Layout} {s : Cursor} {x : Message}
  {tr : Batch} {source : Backend} {db : Accounts}

theorem Kept.trans (one : Kept a r t) (two : Kept a t u) : Kept a r u :=
  ⟨two.object.trans one.object,two.count.trans one.count,two.entries.trans one.entries⟩

theorem kept (r : Reference) (away : external a w) : Kept a r (copyRun r w) := by
  induction w generalizing r with
  | skip => exact ⟨rfl,rfl,rfl⟩
  | pair x y left right =>
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp away
    exact (left r one).trans (right _ two)
  | scope => contradiction
  | edit op =>
    cases op with
    | balance b _ | nonce b _ =>
      have diff : a ≠ b := Ne.symm (bne_iff_ne.mp away)
      cases found : r.current.ledger.view.objects b <;>
        constructor <;>
          simp [copyRun,VMFlow.view,applyEdit,change,accountEdit,record,dirtied,Rollback.View.set,
            put,diff,found,logged,capture,List.filterMap_append]
    | touch b =>
      have diff : a ≠ b := Ne.symm (bne_iff_ne.mp away)
      constructor <;> simp [copyRun,VMFlow.view,applyEdit,change,record,dirtied,put,diff,
        logged,capture,List.filterMap_append]
    | _ => contradiction

def debit (p : Layout) (s : Cursor) (x : Message) (nonce : Nat) : Work :=
  let sender := p.context.sender
  let bought := GasFees.buy (offer p x) s.payer s.pool
  .pair (if GasFees.prepay (offer p x) = 0 then .skip else .edit (.balance sender bought.balance))
    (.edit (.nonce sender (nonce+1)))

def credit (p : Layout) (s : Cursor) (x : Message) (tr : Batch) : Work :=
  let next := proceed p s x tr
  let use := VMFlow.usage tr.tail.halt
  .pair (if GasFees.returnValue (offer p x) use = 0 then .skip
         else .edit (.balance p.context.sender next.payer))
    (if GasFees.reward (offer p x) use = 0 then .skip
     else .edit (.balance p.context.coinbase next.beneficiary))

def envelope (p : Layout) (s : Cursor) (x : Message) (tr : Batch) (nonce : Nat) : Work :=
  .pair (debit p s x nonce) (.pair (tr.transaction (env p s x)) (credit p s x tr))

theorem separate (limits : Within p s) (owner : a = p.context.address ∨ a = p.peer)
    (x : Message) (tr : Batch) (nonce : Nat) :
    external a (debit p s x nonce) ∧ external a (credit p s x tr) := by
  have ids := limits.identities
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    not_or,List.nodup_nil,and_true] at ids
  have apart : p.context.sender ≠ a ∧ p.context.coinbase ≠ a := by
    rcases owner with rfl|rfl <;> simp_all
  constructor
  · unfold debit
    dsimp only
    split <;> simp [external,apart]
  · unfold credit
    dsimp only
    split <;> split <;> simp [external,apart]

structure Records (a : Nat) (t : Reference) (result : Run) : Prop where
  entries : logged a t = result.entries
  dirty : t.current.ledger.dirties a = result.entries.length

theorem feeJournal (source : Backend) {obj : Rollback.Account} {c : Bool} {cells : Table}
    (limits : Within p s) (owner : a = p.context.address ∨ a = p.peer)
    (ran : Ran (env p s x) (budget p s x) tr) (nonce : Nat)
    (good : StateFinal.All c cells) (seen : shows a obj r cells)
    (empty : logged a r = []) (clean : r.current.ledger.dirties a = 0) :
    let body := tr.transaction (env p s x)
    let after := copyRun r (envelope p s x tr nonce)
    let result := run source c a cells body
    Records a after result ∧ shows a obj after result.cells := by
  let start := copyRun r (debit p s x nonce)
  let body := tr.transaction (env p s x)
  obtain ⟨outside,paid⟩ := separate limits owner x tr nonce
  have one := kept r outside
  have two := kept (copyRun start body) paid
  have valid : localOps body := family ran
  have pre : shows a obj start cells := one.object.trans seen
  have begin : logged a start = [] := one.entries.trans empty
  have marked : Marks a start := by
    unfold Marks
    rw [begin]
    exact one.count.trans clean
  have counted := marks marked valid
  have relation := linked source good pre valid
  have entries := relation.history
  rw [begin,List.nil_append] at entries
  have count := two.count.trans counted
  rw [entries] at count
  exact ⟨⟨two.entries.trans entries,count⟩,two.object.trans relation.visible⟩

-- Extend the storage projection to already-existing, separate payer
-- and beneficiary objects. The nonce and revision number are independent.
def opening (p : Layout) (s : Cursor) (x : Message) (nonce rev : Nat) : Reference :=
  let v := seed (env p s x)
  let actors := fun a =>
    if a = p.context.sender then some ({balance := s.payer,nonce} : Rollback.Account)
    else if a = p.context.coinbase then some ({balance := s.beneficiary} : Rollback.Account)
    else v.objects a
  ⟨{ledger := {view := {v with objects := actors}}},[],rev⟩

def posted (p : Layout) (s : Cursor) (x : Message) (tr : Batch) (nonce rev : Nat) :=
  copyRun (opening p s x nonce rev) (envelope p s x tr nonce)

structure Included (source : Backend) (p : Layout) (s : Cursor) (x : Message) (tr : Batch)
    (db : Accounts) (nonce rev : Nat) : Prop where
  executed : VMCalls.execute (project (opening p s x nonce rev)) (envelope p s x tr nonce) =
    some (project (posted p s x tr nonce rev))
  parent : Records p.context.address (posted p s x tr nonce rev)
    (run source db.parent.cleared p.context.address db.parent.cells (tr.transaction (env p s x)))
  peer : Records p.peer (posted p s x tr nonce rev)
    (run source db.peer.cleared p.peer db.peer.cells (tr.transaction (env p s x)))

theorem included (source : Backend) (limits : Within p s) (initial : Live db s.images)
    (ran : Ran (env p s x) (budget p s x) tr) (nonce rev : Nat) :
    Included source p s x tr db nonce rev := by
  let e := env p s x
  let r := opening p s x nonce rev
  have ids := limits.identities
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    not_or,List.nodup_nil,and_true] at ids
  have parent : shows p.context.address (front e) r db.parent.cells := by
    have left : p.context.address ≠ p.context.sender := Ne.symm ids.1.2.1
    have right : p.context.address ≠ p.context.coinbase := Ne.symm ids.2.1.1
    simp only [shows,VMFlow.view,r,opening,if_neg left,if_neg right,seed,initial.parent.values]
    rw [if_pos (show p.context.address = e.p.context.address by rfl)]
    rfl
  have peer : shows p.peer (back e) r db.peer.cells := by
    have left : p.peer ≠ p.context.sender := Ne.symm ids.1.2.2
    have right : p.peer ≠ p.context.coinbase := Ne.symm ids.2.1.2
    simp only [shows,VMFlow.view,r,opening,if_neg left,if_neg right,seed,initial.peer.values]
    rw [if_neg (show p.peer ≠ e.p.context.address from Ne.symm limits.distinct),
      if_pos (show p.peer = e.b by rfl)]
    rfl
  exact ⟨(nestedScopes r (Rollback.validStart _ _) (envelope p s x tr nonce)).run,
    (feeJournal source limits (.inl rfl) ran nonce initial.parent.well.good parent rfl rfl).1,
    (feeJournal source limits (.inr rfl) ran nonce initial.peer.well.good peer rfl rfl).1⟩

theorem Follows.payments {rows : List Item} {i : Item} (history : Follows source p s db rows)
    (limits : Within p s) (initial : Live db s.images)
    (earlier later : List Item) (occurs : rows = earlier ++ i :: later) (nonce rev : Nat) :
    Included source p i.start i.msg i.trace (storeAll source p db earlier) nonce rev := by
  subst rows
  induction earlier generalizing s db with
  | nil =>
    cases history with
    | next _ ran => exact included source limits initial ran nonce rev
  | cons a earlier ih =>
    cases history with
    | next _ _ bill state rest => exact ih bill.bounded (state.live _) rest

end Ghost.VMFinal

#print axioms Ghost.VMFinal.Kept.trans
#print axioms Ghost.VMFinal.kept
#print axioms Ghost.VMFinal.separate
#print axioms Ghost.VMFinal.feeJournal
#print axioms Ghost.VMFinal.included
#print axioms Ghost.VMFinal.Follows.payments
