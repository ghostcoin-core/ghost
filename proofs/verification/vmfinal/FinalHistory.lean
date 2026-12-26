import FinalMessage
import SiblingUnique

namespace Ghost.VMFinal

open Ghost.StateFinal (Backend get getCommitted)
open Ghost.VMFlow (usage)
open Ghost.VMSiblings (Batch)
open Ghost.GasFees (charged refund burned)
open Ghost.VMCalls (Work)

structure Item where
  start : Cursor
  msg : Message
  trace : Batch

def Item.ctx (p : Layout) (i : Item) := env p i.start i.msg
def Item.after (p : Layout) (i : Item) := proceed p i.start i.msg i.trace
def Item.price (p : Layout) (i : Item) := charged (offer p i.msg) (usage i.trace.tail.halt)
def Item.returned (p : Layout) (i : Item) := refund (offer p i.msg) (usage i.trace.tail.halt)
def Item.burn (p : Layout) (i : Item) := burned (offer p i.msg) (usage i.trace.tail.halt)
def Item.spent (p : Layout) (i : Item) :=
  intrinsic p i.start i.msg + (i.trace.costs (i.ctx p)).sum
def Item.logCount (p : Layout) (i : Item) := (i.trace.logs (i.ctx p)).length
def Item.write (source : Backend) (p : Layout) (db : Accounts) (i : Item) :=
  applyTx source (i.ctx p) i.trace db i.msg.boundary

-- A VM revert or exception produces a receipt and a following state.
-- A rejected input or an unsupported execution has no accepted replay.
def many (p : Layout) : Cursor → List Message → Option (List Item)
  | _,[] => some []
  | s,x::xs => do
    let tr ← evaluate p s x
    let rest ← many p (proceed p s x tr) xs
    pure (⟨s,x,tr⟩ :: rest)

def last (p : Layout) : Cursor → List Item → Cursor
  | s,[] => s
  | _,i::rest => last p (i.after p) rest

def storeAll (source : Backend) (p : Layout) (db : Accounts) (xs : List Item) :=
  xs.foldl (Item.write source p) db

inductive Follows (source : Backend) (p : Layout) : Cursor → Accounts → List Item → Prop
  | done {s : Cursor} {db : Accounts} (limits : Within p s) (matchesState : Live db s.images) :
      Follows source p s db []
  | next {s : Cursor} {db : Accounts} {x : Message} {tr : Batch} {rest : List Item}
      (admission : Admitted p s x)
      (ran : Ran (env p s x) (budget p s x) tr)
      (bill : Paid p s x tr)
      (state : Execution source (env p s x) (budget p s x) tr db)
      (later : Follows source p (proceed p s x tr)
        (applyTx source (env p s x) tr db x.boundary) rest) :
      Follows source p s db (⟨s,x,tr⟩ :: rest)

variable {source : Backend} {p : Layout} {s : Cursor} {db : Accounts} {xs : List Message}
  {rows : List Item} {x : Message} {tr : Batch}

theorem processed (source : Backend) (limits : Within p s) (matchesState : Live db s.images)
    (accepted : many p s xs = some rows) :
    rows.map Item.msg = xs ∧ Follows source p s db rows := by
  induction xs generalizing s db rows with
  | nil =>
    obtain rfl := Option.some.inj accepted
    exact ⟨rfl,.done limits matchesState⟩
  | cons x xs ih =>
    obtain ⟨tr,first,more⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨tail,rest,eq⟩ := Option.bind_eq_some_iff.mp more
    have same : (⟨s,x,tr⟩ : Item) :: tail = rows := Option.some.inj eq
    subst rows
    obtain ⟨admission,ran⟩ := played limits first
    have state := execute (db := db) (e := env p s x) source matchesState limits.distinct ran
    have bill := chargedOnce limits admission ran
    obtain ⟨ordered,later⟩ := ih bill.bounded (state.live x.boundary) rest
    exact ⟨by simp [ordered],.next admission ran bill state later⟩

theorem Follows.finished (f : Follows source p s db rows) :
    Within p (last p s rows) ∧ Live (storeAll source p db rows) (last p s rows).images := by
  induction f with
  | done bound live => exact ⟨bound,live⟩
  | next _ _ _ _ _ ih => exact ih

structure Totals (p : Layout) (s : Cursor) (rows : List Item) : Prop where
  used : (last p s rows).used = s.used + (rows.map (Item.price p)).sum
  index : (last p s rows).index = s.index + rows.length
  logs : (last p s rows).logs = s.logs + (rows.map (Item.logCount p)).sum
  units : (rows.map (Item.price p)).sum + (rows.map (Item.returned p)).sum =
    (rows.map (Item.spent p)).sum
  cash : (last p s rows).payer + (last p s rows).beneficiary + (rows.map (Item.burn p)).sum =
    s.payer + s.beneficiary

theorem Follows.totals (f : Follows source p s db rows) : Totals p s rows := by
  induction f with
  | done _ _ => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | @next s db x tr rest _ _ paid _ _ ih =>
    let i : Item := ⟨s,x,tr⟩
    have used : (i.after p).used = s.used + i.price p := rfl
    have count : (i.after p).index = s.index + 1 := rfl
    have logged : (i.after p).logs = s.logs + i.logCount p := rfl
    have units : i.price p + i.returned p = i.spent p := paid.units
    have cash : (i.after p).payer + (i.after p).beneficiary + i.burn p =
        s.payer + s.beneficiary := paid.cash
    change Totals p (i.after p) rest at ih
    change Totals p s (i::rest)
    constructor
    · rw [last,ih.used,used,List.map_cons,List.sum_cons,Nat.add_assoc]
    · rw [last,ih.index,count,List.length_cons]; omega
    · rw [last,ih.logs,logged,List.map_cons,List.sum_cons,Nat.add_assoc]
    · have sum := ih.units
      simp only [List.map_cons,List.sum_cons]
      omega
    · have sum := ih.cash
      rw [last,List.map_cons,List.sum_cons]
      omega

theorem Follows.pool (f : Follows source p s db rows) (limits : Within p s) :
    (last p s rows).pool + (rows.map (Item.price p)).sum = s.pool := by
  have beginGas := limits.block
  have endGas := f.finished.1.block
  have total := f.totals.used
  omega

theorem Follows.readback (f : Follows source p s db rows) (read : Backend) (k : Nat) :
    let after := storeAll source p db rows
    let data := (last p s rows).images
    get read after.parent k = image data.parent k ∧ getCommitted read after.parent k = image data.parent k ∧
    get read after.peer k = image data.peer k ∧ getCommitted read after.peer k = image data.peer k := by
  have one := f.finished.2.parent.getters read k
  have two := f.finished.2.peer.getters read k
  exact ⟨one.1,one.2.1,two.1,two.2.1⟩

theorem independence (limits : Within p s) (same : Live db s.images) (ok : many p s xs = some rows)
    (left right read : Backend) (k : Nat) :
    let a := storeAll left p db rows
    let b := storeAll right p db rows
    get read a.parent k = get read b.parent k ∧ get read a.peer k = get read b.peer k := by
  have one := (processed left limits same ok).2.readback read k
  have two := (processed right limits same ok).2.readback read k
  exact ⟨one.1.trans two.1.symm,one.2.2.1.trans two.2.2.1.symm⟩

end Ghost.VMFinal

#print axioms Ghost.VMFinal.processed
#print axioms Ghost.VMFinal.Follows.finished
#print axioms Ghost.VMFinal.Follows.totals
#print axioms Ghost.VMFinal.Follows.pool
#print axioms Ghost.VMFinal.Follows.readback
#print axioms Ghost.VMFinal.independence
