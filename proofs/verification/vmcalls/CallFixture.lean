import CallEffects
import StoreRules

namespace Ghost.VMCalls

open Ghost.Rollback

structure SlotSample where
  stored : Nat
  transient : Nat
  warm : Bool
  deriving DecidableEq

structure StateSample where
  sender : Nat
  target : Nat
  existsTarget : Bool
  warm : Bool
  child : SlotSample
  grand : SlotSample
  grandWarm : Bool
  refund : Nat
  logs : Nat
  deriving DecidableEq

structure Observation where
  kind : Kind
  parent : Parent
  target : Target
  args : List Nat
  env : VMMemory.Context
  gas : Nat
  memory : List UInt8
  charged : VMMemory.Outcome
  path : Path
  input : Option (Nat × List UInt8)
  exit : Child
  resumed : Option Resume
  writes : Bool
  sub : Option Exit
  before : StateSample
  snapshotsTaken : Nat
  after : StateSample

def operands (xs : List Nat) : VMMemory.Args := fun i => xs[i]?.getD 0

def Observation.site (e : Observation) : Site :=
  ⟨e.kind,operands e.args,e.env,⟨32,3⟩,e.gas⟩

def entry (s : Site) (path : Path) (memory : List UInt8) :=
  match path with
  | .entered _ => some (grant s,inputs s.kind s.args memory)
  | _ => none

def agrees (e : Observation) : Bool :=
  let s := e.site
  let path := dispatch e.kind e.parent e.target s.args
  decide (e.gas < VMMemory.modulus ∧ e.args.length = arity e.kind ∧
    debit s = e.charged ∧ e.charged.status = .enter ∧
    e.charged.mem.bytes = e.memory.length ∧ path = e.path ∧
    entry s path e.memory = e.input ∧ e.exit.left ≤ grant s ∧
    parentResult s e.memory path e.exit = e.resumed)

-- All fixture addresses are distinct. The grandchild is called with
-- value zero and performs a clean storage clear followed by TSTORE/LOG0.
def nextAddr := 0x123457

def Observation.active (e : Observation) :=
  (callee e.kind e.parent e.target e.site.args).self

def initial (e : Observation) : Reference :=
  let s := e.before
  let dest := address e.site.args
  let account := fun (a : Nat) (bal : Nat) =>
    let slot := if a = e.active then s.child.stored else if a = nextAddr then s.grand.stored else 0
    some ({ balance := bal, storage := put (fun _ => 0) 1 slot } : Account)
  let v : View := {
    objects := fun a =>
      if a = e.parent.self then account a s.sender
      else if a = dest ∧ s.existsTarget then account a s.target
      else if a = nextAddr ∧ e.sub.isSome then account a 0 else none
    warm := fun a => a = e.parent.self || (a = dest && s.warm) || (a = nextAddr && s.grandWarm)
    slots := fun (a,k) => k = 1 && ((a = e.active && s.child.warm) || (a = nextAddr && s.grand.warm))
    transient := fun (a,k) => if k = 2 then
      if a = e.active then s.child.transient else if a = nextAddr then s.grand.transient else 0
      else 0
    logs := fun tx => if tx = 0 then List.replicate s.logs (0,0) else []
    logSize := s.logs
    refund := s.refund }
  ⟨{ ledger := { view := v } },[],0⟩

def sample (e : Observation) (v : View) : StateSample :=
  let dest := address e.site.args
  let get := fun (a : Nat) => (v.objects a).getD {}
  let slot := fun (a : Nat) => SlotSample.mk ((get a).storage 1) (v.transient (a,2)) (v.slots (a,1))
  ⟨(get e.parent.self).balance,(get dest).balance,(v.objects dest).isSome,v.warm dest,
    slot e.active,slot nextAddr,v.warm nextAddr,v.refund,v.logSize⟩

def edits (xs : List Edit) : Work :=
  xs.foldr (fun edit rest => .pair (.edit edit) rest) .skip

def prepareFixture (e : Observation) : Work :=
  let dest := address e.site.args
  let n := amount e.kind e.site.args
  let create := if e.target.present then Work.skip else .edit (.create dest)
  let pay := if n ≠ 0 then edits [.balance e.parent.self (e.before.sender - n),.balance dest (e.before.target+n)]
    else if e.env.empty then Work.edit (.touch dest) else .skip
  setup e.kind (.pair create pay) (.pair create (if e.env.empty then .edit (.touch dest) else .skip))

-- On static write protection the dynamic charge has prepared a refund
-- and slot access, but the instruction does not write a storage value.
def storeFixture (a refund : Nat) (ro : Bool) : Work :=
  let start := edits [.slot a 1,.refund (refund + (storeQuote 9 9 0 false).add)]
  .pair start (if ro then .skip else edits [.storage a 1 0,.transient a 2 17,.log 0 0])

def bodyFixture (e : Observation) : Work :=
  let first := if e.writes then storeFixture e.active e.before.refund (e.parent.readOnly || e.kind = .static)
    else Work.skip
  match e.sub with
  | none => first
  | some result =>
    let a := operands [50000,nextAddr,0,0,0,0,0]
    let p := callee e.kind e.parent e.target e.site.args
    .pair first (effects a (dispatch .call p {} a) ⟨result,0,[]⟩ .skip
      (storeFixture nextAddr (e.before.refund + clearCredit) false))

def observedWork (e : Observation) : Work :=
  effects e.site.args e.path e.exit (prepareFixture e) (bodyFixture e)

def stateAgrees (e : Observation) : Bool :=
  let start := initial e
  let after := copyRun start (observedWork e)
  decide (sample e start.current.ledger.view = e.before ∧
    after.next = e.snapshotsTaken ∧ sample e after.current.ledger.view = e.after)

structure StoreObservation where
  gas : Nat
  original : Nat
  current : Nat
  value : Nat
  warm : Bool
  before : Nat
  quote : Option Nat
  updated : Nat
  slotWarm : Bool
  paid : Bool

def storeAgrees (e : StoreObservation) : Bool :=
  match checkStore e.gas e.original e.current e.value e.warm with
  | none => decide (e.quote = none ∧ e.before = e.updated ∧ e.warm = e.slotWarm ∧ e.paid = false)
  | some q => decide (e.quote = some q.cost ∧ q.update e.before = some e.updated ∧
      e.slotWarm = true ∧ (e.paid = true ↔ q.cost ≤ e.gas))

end Ghost.VMCalls
