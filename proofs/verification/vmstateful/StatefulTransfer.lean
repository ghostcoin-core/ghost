import StatefulCall

namespace Ghost.VMStateful

open Ghost.VMFlow
open Ghost.Rollback (Reference Account View applyEdit change record accountEdit put)
open Ghost.VMCalls (Work copyRun save warm)

-- The parts of a Mirror that belong to a single contract. The global
-- refund, log sequence and address list belong to the executing frame.
structure Local (p : Program) (a : Nat) (base : Account) (w : World) (v : View) : Prop where
  storage : v.objects a = some (contract p base w)
  warm : ∀ key, v.slots (a,key) = decide (key ∈ w.warm)
  transit : ∀ key, v.transient (a,key) = lookup key w.transient

variable {p : Program} {a b : Nat} {base guest : Account} {w : World} {v u : View}
  {r : Reference} {d : Request}

theorem isolate (seen : Mirror p a base w v) : Local p a base w v :=
  ⟨seen.storage,seen.warm,seen.transit⟩

theorem Local.preserve (seen : Local p a base w v) (fixed : Other a v u) : Local p a base w u :=
  ⟨fixed.account.trans seen.storage,fun k => (fixed.slots k).trans (seen.warm k),
    fun k => (fixed.temp k).trans (seen.transit k)⟩

def initialSlots (d : Request) : World := {warm := d.storage.warm}

def paidBase (base : Account) (value : Nat) := {base with balance := base.balance-value}

def deliver (d : Request) (base guest : Account) : Work :=
  if d.value = 0 then .skip else send d.a d.b base.balance guest.balance d.value

def enterLedger (d : Request) (base guest : Account) (r : Reference) :=
  copyRun (save (warm r d.site.args)) (deliver d base guest)

theorem switchIn (parent : Mirror d.p d.a base d.s.world (view r))
    (sibling : Local d.child d.b guest (initialSlots d) (view r)) :
    Mirror d.p d.a base d.marked (view (warm r d.site.args)) ∧
    Mirror d.child d.b guest d.initial.world (view (warm r d.site.args)) := by
  have marked : Mirror d.p d.a base d.marked (view (warm r d.site.args)) :=
    mirrorAddress parent d.b
  have untouched : Other d.b (view r) (view (warm r d.site.args)) := by
    unfold view
    rw [VMCalls.warmView]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩
  have kept := sibling.preserve untouched
  refine ⟨marked,?_,kept.warm,kept.transit,marked.counter,marked.logs,marked.size,marked.addresses⟩
  rw [kept.storage]
  simp only [contract,Request.initial,readParked,initialSlots]

theorem payLocal {payee : Account} (different : a ≠ b)
    (sync : Mirror p a base w (view r)) (destination : (view r).objects b = some payee)
    (value : Nat) :
    Local p a (paidBase base value) w
      (view (copyRun (save r) (send a b base.balance payee.balance value))) := by
  have old := sync.storage
  unfold view at old destination
  simp only [send,view,copyRun,save,applyEdit,change,accountEdit,old,Option.map_some,record,
    View.set,put,if_neg (Ne.symm different),destination]
  exact ⟨by simp [put,contract,paidBase,different],sync.warm,sync.transit⟩

theorem transfer (different : d.a ≠ d.b) (parent : Mirror d.p d.a base d.s.world (view r))
    (sibling : Local d.child d.b guest (initialSlots d) (view r)) :
    Local d.p d.a (paidBase base d.value) d.marked (view (enterLedger d base guest r)) ∧
    Mirror d.child d.b (received guest d.value) d.initial.world (view (enterLedger d base guest r)) := by
  obtain ⟨caller,child⟩ := switchIn parent sibling
  simp only [enterLedger,deliver]
  split
  · next zero =>
      simp only [zero,paidBase,received,Nat.sub_zero,Nat.add_zero]
      exact ⟨isolate caller,child⟩
  · exact ⟨payLocal different caller child.storage d.value,
      receiveMirror different caller.storage child d.value⟩

theorem switchOut (parent : Local d.p d.a base d.marked v) (child : Mirror d.child d.b guest w v) :
    Mirror d.p d.a base (shared d w) v := by
  refine ⟨?_,parent.warm,parent.transit,child.counter,child.logs,child.size,child.addresses⟩
  rw [parent.storage]
  simp only [contract,shared,readParked,Request.marked,mark]

end Ghost.VMStateful

#print axioms Ghost.VMStateful.isolate
#print axioms Ghost.VMStateful.Local.preserve
#print axioms Ghost.VMStateful.switchIn
#print axioms Ghost.VMStateful.payLocal
#print axioms Ghost.VMStateful.transfer
#print axioms Ghost.VMStateful.switchOut
