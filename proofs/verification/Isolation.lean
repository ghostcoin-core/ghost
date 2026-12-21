import Execution
import Content

/- Observable consequences of the ordinary write sets. Restrict the
   marker projection to raw keys of interest. Metadata stored under
   derived keys on the same accounts must be separate from them. -/
namespace Ghost.Journal
open Spend

variable {α : Type}

structure Watch where
  raw : Slot → Bool
  accounts : ∀ p, raw p → p.1 = coinAccount ∨ p.1 = dataAccount

theorem separate :
    coinTree ≠ coinAccount ∧ dataTree ≠ dataAccount ∧
    dataTree ≠ coinAccount ∧ coinTree ≠ dataAccount ∧
    totals ≠ coinAccount ∧ totals ≠ dataAccount ∧ coinAccount ≠ dataAccount :=
  by decide +kernel

def Watch.quiet (w : Watch) : Edit α → Prop
  | .put (.storage p) _ => ¬ w.raw p
  | .emit _ _ => False
  | _ => True

theorem unrelated (w : Watch) (a : Address) (k v : Spend.Word)
    (ok : a = coinTree ∨ a = dataTree ∨ a = totals) :
    w.quiet (α := α) (.put (.storage (a,k)) v) := by
  intro h
  have one := w.accounts (a,k) h
  simp only at one
  rcases ok with rfl | rfl | rfl <;> revert one <;> decide +kernel

def Frame.markers (f : Frame α) (w : Watch) : Store :=
  fun p => if w.raw p then f.view.get (.storage p) else 0

structure Observation (α : Type) where
  markers : Store
  logs : Spend.Word → List (Nat × α)
  count : Nat

def Frame.observe (f : Frame α) (w : Watch) : Observation α :=
  ⟨f.markers w, f.view.logs, f.view.count⟩

def Observation.mark (x : Observation α) (p : Slot) : Observation α :=
  { x with markers := fun q => if q = p then 1 else x.markers q }

def Observation.log (x : Observation α) (tx : Spend.Word) (v : α) : Observation α :=
  { x with logs := fun id => if id = tx then (x.count,v)::x.logs id else x.logs id
           count := x.count+1 }

theorem pushMark (f : Frame α) (w : Watch) {p : Slot} (ok : w.raw p) :
    (f.push (.put (.storage p) 1)).observe w = (f.observe w).mark p := by
  unfold Frame.observe Observation.mark
  congr 1
  funext q
  by_cases h : q = p <;> simp [Frame.markers, Frame.push,State.write,h,ok]

theorem pushLog (f : Frame α) (w : Watch) (tx : Spend.Word) (x : α) :
    (f.push (.emit tx x)).observe w = (f.observe w).log tx x := rfl

theorem quietOne (f : Frame α) (w : Watch) {e : Edit α} (ok : w.quiet e) :
    (f.push e).observe w = f.observe w := by
  cases e with
  | emit => contradiction
  | put k v =>
    unfold Frame.observe
    congr 1
    funext p
    cases k with
    | storage slot =>
      have quiet : ¬w.raw slot := ok
      by_cases h : p = slot
      · simp [Frame.markers,h,quiet]
      · simp [Frame.markers,Frame.push,State.write,h]
    | _ => simp [Frame.markers,Frame.push,State.write]

theorem quietMany (f : Frame α) (w : Watch) (xs : List (Edit α))
    (ok : ∀ e ∈ xs, w.quiet e) : (f.apply xs).observe w = f.observe w := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    change ((f.push a).apply xs).observe w = _
    rw [ih _ (fun e h => ok e (List.mem_cons_of_mem a h)),quietOne _ _ (ok a List.mem_cons_self)]

structure WriteSet (α : Type) where
  tx : Spend.Word
  payload : α
  key : Option Slot
  other : Phase → List (Edit α)
  failed : Phase → Bool

-- The additional writes are only those actually performed, including
-- any metadata, tree and totals updates. Only a spend has a raw key.
def WriteSet.matches (w : Watch) (x : WriteSet α) :=
  (∀ p, x.key = some p → w.raw p) ∧ (∀ phase e, e ∈ x.other phase → w.quiet e)

def WriteSet.ops (x : WriteSet α) : Phase → List (Edit α)
  | .mark => match x.key with
    | some p => [.put (.storage p) 1]
    | none => []
  | .receipt => [.emit x.tx x.payload]
  | _ => []

def WriteSet.effects (x : WriteSet α) : Effects α :=
  ⟨fun phase => x.ops phase ++ x.other phase, x.failed⟩

def WriteSet.project (x : WriteSet α) (view : Observation α) : Phase → Observation α
  | .mark => match x.key with
    | some p => view.mark p
    | none => view
  | .receipt => view.log x.tx x.payload
  | _ => view

theorem onePhase {x : WriteSet α} {w} (ok : x.matches w)
    (f : Frame α) (op : Phase) :
    (f.apply (x.effects.writes op)).observe w = x.project (f.observe w) op := by
  unfold WriteSet.effects
  simp only [applyAppend,quietMany _ w _ (ok.2 op)]
  cases op <;> try rfl
  cases h : x.key
  · simp [WriteSet.ops,WriteSet.project,h,Frame.apply]
  · simpa [WriteSet.ops,WriteSet.project,h,Frame.apply] using pushMark f w (ok.1 _ h)

def WriteSet.expected (x : WriteSet α) (view : Observation α) (p : Program) :=
  p.foldl (fun old op => x.project old op.1) view

theorem projected {x : WriteSet α} {w} (ok : x.matches w)
    (f : Frame α) (p : Program) :
    (f.apply (published p x.effects)).observe w = x.expected (f.observe w) p := by
  induction p generalizing f with
  | nil => rfl
  | cons op ps ih =>
    change (f.apply (x.effects.writes op.1 ++ published ps x.effects)).observe w = _
    rw [applyAppend,ih,onePhase ok]
    rfl

theorem spendEffects {x : WriteSet α} {w} (ok : x.matches w)
    {p : Program} (spend : p = coinSpend ∨ p = dataSpend)
    (f : Frame α) {slot} (mark : x.key = some slot) :
    (f.apply (published p x.effects)).observe w =
      ((f.observe w).mark slot).log x.tx x.payload := by
  rw [projected ok]
  rcases spend with rfl|rfl <;>
    simp [WriteSet.expected,coinSpend,dataSpend,WriteSet.project,mark]

theorem depositEffects {x : WriteSet α} {w} (ok : x.matches w)
    {p : Program} (deposit : p = coinDeposit ∨ p = dataDeposit)
    (f : Frame α) :
    (f.apply (published p x.effects)).observe w =
      (f.observe w).log x.tx x.payload := by
  rw [projected ok]
  rcases deposit with rfl | rfl <;> rfl

end Ghost.Journal
#print axioms Ghost.Journal.separate
#print axioms Ghost.Journal.unrelated
#print axioms Ghost.Journal.pushMark
#print axioms Ghost.Journal.pushLog
#print axioms Ghost.Journal.quietOne
#print axioms Ghost.Journal.quietMany
#print axioms Ghost.Journal.onePhase
#print axioms Ghost.Journal.projected
#print axioms Ghost.Journal.spendEffects
#print axioms Ghost.Journal.depositEffects
