import SharedBridge
import SharedLocal

namespace Ghost.VMShared

open Ghost.VMFlow
open Ghost.VMStateful (Request Run Frame childCredit Other otherWork owned untouched)
open Ghost.VMCalls (Work copyRun save warm)
open Ghost.Rollback (Reference Account View applyEdit change accountEdit record put project)

-- The transaction call is the only value transfer. A zero value between
-- existing nonempty accounts does not journal a balance update.
def payment (d : Request) (base payer : Account) : Work :=
  if d.p.value = 0 then .skip else
    send d.p.context.sender d.a payer.balance base.balance d.p.value

def nested (d : Request) (f : Frame) :=
  VMCalls.effects d.site.args (route d.p d.site) (childResult f.halt) .skip f.body

def beginning (d : Request) (base payer : Account) (tr : Run) :=
  Work.pair (payment d base payer) tr.first.body

def into (d : Request) (base payer : Account) (tr : Run) :=
  Work.pair (beginning d base payer tr) (.pair (.edit (.address d.b)) (.scope false .skip))

def through (d : Request) (base payer : Account) (tr : Run) :=
  Work.pair (beginning d base payer tr) (nested d tr.middle)

def transaction (d : Request) (base payer : Account) (tr : Run) :=
  Work.scope (!tr.last.halt.why.success) (.pair (through d base payer tr) tr.last.body)

def debited (payer : Account) (amount : Nat) := {payer with balance := payer.balance - amount}

structure Kept (d : Request) (base payer : Account) (r : Reference)
    (amount : Nat) (w : World) (v : View) : Prop where
  caller : Mirror d.p d.a (received base amount) w v
  sender : v.objects d.p.context.sender = some (debited payer amount)
  peer : Other d.b (view r) v

variable {d : Request} {tr : Run} {budget : Nat} {f : Frame} {base payer : Account} {r t : Reference}

structure Prepared (d : Request) (base payer : Account) (budget : Nat) (r : Reference) : Prop where
  valid : Rollback.Valid r
  distinct : d.p.context.sender ≠ d.a
  paid : (view r).objects d.p.context.sender = some payer
  caller : Mirror d.p d.a base (start d.p budget).world (view r)

theorem pay (run : Entered d) (ready : Prepared d base payer budget r) :
    Kept d base payer r d.p.value (start d.p budget).world (view (copyRun (save r) (payment d base payer))) := by
  simp only [payment]
  split
  · next free =>
      rw [free]
      exact ⟨ready.caller,ready.paid,untouched _ _⟩
  · refine ⟨receiveMirror ready.distinct ready.paid ready.caller d.p.value,?_,?_⟩
    · have start := ready.paid
      have target := ready.caller.storage
      unfold view at start target
      simp only [send,view,copyRun,save,applyEdit,change,accountEdit,start,Option.map_some,record,
        View.set,put,if_neg (Ne.symm ready.distinct),target]
      simp [debited,ready.distinct]
    · have start := ready.paid
      have target := ready.caller.storage
      unfold view at start target
      simp only [send,view,copyRun,save,applyEdit,change,accountEdit,start,Option.map_some,record,
        View.set,put,if_neg (Ne.symm ready.distinct),target]
      exact ⟨by simp [put,Ne.symm run.distinct,Ne.symm run.sender],fun _ => rfl,fun _ => rfl⟩

theorem Kept.edits {w u : World} {value : Nat} {work : Work}
    (before : Kept d base payer r value w (view t)) (different : d.p.context.sender ≠ d.a)
    (run : Entered d) (edits : owned d.a work)
    (mirrored : Mirror d.p d.a (received base value) u (view (copyRun t work))) :
    Kept d base payer r value u (view (copyRun t work)) :=
  ⟨mirrored,(otherWork t (Ne.symm different) edits).account.trans before.sender,
   before.peer.trans (otherWork t run.distinct edits)⟩

theorem beforeCall (checked : Checked d budget tr) (ready : Prepared d base payer budget r) :
    Kept d base payer r d.p.value d.s.world (view (copyRun (save r) (beginning d base payer tr))) := by
  have paid := pay checked.route ready
  have executed := checked.early.mirror paid.caller
  rw [checked.cut] at executed
  exact paid.edits ready.distinct checked.route checked.early.edits executed

theorem markEntry {amount : Nat} (prior : Kept d base payer r amount d.s.world (view t)) :
    Kept d base payer r amount d.marked (view (warm t d.site.args)) := by
  refine ⟨mirrorAddress prior.caller d.b,?_,prior.peer.trans ?_⟩
  · unfold view
    rw [VMCalls.warmView]
    exact prior.sender
  · unfold view
    rw [VMCalls.warmView]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩

theorem noSend (run : Entered d) (move touch : Work) :
    VMCalls.setup d.k move touch = .skip := by
  rcases run.kind with k|k <;> rw [k] <;> rfl

theorem invokeBody (run : Entered d) (f : Frame) :
    nested d f = Work.pair (.edit (.address d.b)) (.scope (!f.halt.why.success) (.pair .skip f.body)) := by
  rw [nested,routed run]
  have result := (childCredit f).2
  by_cases ok : f.halt.why.success
  · simp only [VMCalls.effects,VMCalls.snapshots,VMCalls.rollback,result.mpr ok,
      ne_eq,not_true_eq_false,decide_false,↓reduceIte,ok,Bool.not_true]; rfl
  · have err := mt result.mp ok
    have failed : f.halt.why.success = false := by simpa using ok
    simp only [VMCalls.effects,VMCalls.snapshots,VMCalls.rollback,
      decide_eq_true err,↓reduceIte,failed,Bool.not_false]; rfl

theorem failedChild (valid : Rollback.Valid r) (run : Entered d)
    (failed : f.halt.why.success = false) :
    ∃ db, VMCalls.execute (project r) (nested d f) = some db ∧
      db.journal = (warm r d.site.args).current ∧ db.validRevisions = (project r).validRevisions ∧
      r.next < db.nextRevisionId ∧ db.journal.ledger.view.warm d.b = true := by
  have err : (childResult f.halt).result ≠ .success := fun h => by
    have success := (childCredit f).2.mp h
    rw [failed] at success
    contradiction
  obtain ⟨db,ran,held,retained,later⟩ := VMCalls.failed valid err (frame d) d.site.args .skip f.body
  rw [nested,routed run]
  refine ⟨db,ran,held,retained,later,?_⟩
  rw [held,VMCalls.warmView]
  simp [Request.b,put]

theorem sharedMirror {w : World} {v : View} :
    Mirror (child d) d.a base w v ↔ Mirror d.p d.a base w v := by
  constructor <;> intro h <;>
    exact ⟨h.storage,h.warm,h.transit,h.counter,h.logs,h.size,h.addresses⟩

theorem resumed (checked : Checked d budget tr) (ready : Prepared d base payer budget r) :
    Kept d base payer r d.p.value (after d tr.middle)
      (view (copyRun (save r) (through d base payer tr))) := by
  have start := beforeCall checked ready
  have marked := markEntry start
  have owned : owned d.a (nested d tr.middle) := by
    rw [invokeBody checked.route]
    exact checked.child.edits
  refine start.edits ready.distinct checked.route owned ?_
  rw [invokeBody checked.route,after]
  cases success : tr.middle.halt.why.success with
  | false => exact marked.caller
  | true =>
    have retained := checked.child.mirror (r := save (warm
      (copyRun (save r) (beginning d base payer tr)) d.site.args))
        (sharedMirror.mpr marked.caller) success
    exact sharedMirror.mp retained

end Ghost.VMShared

#print axioms Ghost.VMShared.pay
#print axioms Ghost.VMShared.Kept.edits
#print axioms Ghost.VMShared.beforeCall
#print axioms Ghost.VMShared.markEntry
#print axioms Ghost.VMShared.noSend
#print axioms Ghost.VMShared.invokeBody
#print axioms Ghost.VMShared.failedChild
#print axioms Ghost.VMShared.sharedMirror
#print axioms Ghost.VMShared.resumed
