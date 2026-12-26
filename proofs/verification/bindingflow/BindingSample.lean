import BindingFinal
import SettlementWitness

namespace Ghost.BindingFlow.Sample

open Ghost.Opening (Holder)
open Ghost.Registry (Binding Root Verifier)
open Ghost.Supply (State stock)

structure Account where
  address : Holder
  amount : Nat
  key : Nat
  nonce : Nat
  scheme : Nat
  deriving DecidableEq, Repr

structure Wire where
  order : Order
  key : Nat
  message : Nat
  computed : Nat

structure Ticket where
  kind : Nat
  status : Nat
  used : Nat
  cumulative : Nat
  price : Nat
  deriving DecidableEq, Repr

structure Observation where
  network : Nat
  limit : Nat
  used : Nat
  base : Nat
  miner : Holder
  reward : Nat
  before : List Account
  after : List Account
  payments : List Wire
  bindings : List Binding
  receipts : List Ticket

def find (a : List Account) (q : Holder) :=
  (a.find? (fun t => t.address == q)).getD ⟨q,0,0,0,0⟩

def initial (x : Observation) : State :=
  ⟨fun q => (find x.before q).amount,⟨0,0,0⟩,[],0⟩

def keys (x : Observation) := x.before.map Account.address

def nonces (x : Observation) : Nonces := fun q => (find x.before q).nonce

-- The fixture reads the recorded key and scheme from the parent.
-- No payment in this profile writes registry entries.
def active (x : Observation) (w : Wire) : Row :=
  let account := find x.before w.order.payer
  ⟨w.order,w.key,w.message,account.key,account.scheme⟩

def entries (x : Observation) := x.payments.map (active x)

def root (x : Observation) : Root :=
  ⟨x.network,x.bindings,fun who => (find x.before (BitVec.ofNat 160 who)).key⟩

-- Both functions replay observations. The key of the digest lookup
-- includes every order field. No hashing or signature check runs in Lean.
def digest (x : Observation) : Hash := fun t =>
  ((x.payments.find? (fun w => decide (w.order = t))).map Wire.computed).getD 0

def reported (x : Observation) : Verifier := fun network items =>
  network == x.network && decide (items = x.bindings)

def permitted (x : Observation) :=
  batch (digest x) (reported x) x.network false (root x) (nonces x) (entries x)

def funds (x : Observation) :=
  decide (keys x |>.Nodup) && decide (x.miner ∈ keys x) &&
  decide (stock (keys x) (initial x) + x.reward < 2^256) &&
  BlockSettlement.gates (keys x) x.miner x.base (initial x) x.limit (rows x.base (entries x))

def accountRows (x : Observation) :=
  let result := paid x.miner (initial x) x.base x.reward (entries x)
  let final := finalNonces (nonces x) (entries x)
  x.before.map fun a => {a with amount := result a.address, nonce := final a.address}

def tickets (base : Nat) : Nat → List Row → List Ticket
  | _, [] => []
  | before, r :: rs =>
    let used := charge r
    ⟨0x57,1,used,before+used,GasFees.price (offer base r.order)⟩ ::
      tickets base (before+used) rs

def receiptRows (x : Observation) : List Ticket :=
  ⟨0x56,1,0,0,0⟩ :: tickets x.base 0 (entries x)

def matchesRows (x : Observation) :=
  permitted x && funds x && decide (x.limit = 30000000) &&
    decide (x.used = due (entries x)) &&
    decide (x.receipts = receiptRows x) && decide (x.after = accountRows x)

structure Agrees (x : Observation) : Prop where
  admitted : Admitted (digest x) (reported x) x.network false (root x) (nonces x) (entries x)
  funded : Funded (keys x) x.miner (initial x) x.base x.limit (entries x)
  room : stock (keys x) (initial x) + x.reward < 2^256
  limit : x.limit = 30000000
  used : x.used = due (entries x)
  receipts : x.receipts = receiptRows x
  accounts : x.after = accountRows x

variable {x : Observation}

theorem agreement (ok : matchesRows x = true) : Agrees x := by
  simp only [matchesRows,funds,permitted,Bool.and_eq_true,decide_eq_true_eq,
    BlockSettlement.gatesIff,batchIff] at ok
  obtain ⟨⟨⟨⟨⟨admit,⟨⟨⟨distinct,miner⟩,room⟩,allowed⟩⟩,limit⟩,used⟩,receipts⟩,accounts⟩ := ok
  have safe : Supply.Safe (keys x) (initial x) := by
    refine ⟨distinct,⟨by simp [initial,Escrow.Book.fits],Nat.le_refl _,rfl,.nil,?_⟩,by omega⟩
    simp [initial]
  exact ⟨admit,⟨safe,miner,allowed⟩,room,limit,used,receipts,accounts⟩

theorem used (ok : Agrees x) :
    x.used = 42024 * x.payments.length ∧ x.payments.length ≤ 713 := by
  have eq := noRescue ok.admitted
  have bound := capacity ok.admitted ok.funded (Nat.le_of_eq ok.limit)
  simpa [entries] using And.intro (ok.used.trans eq) bound

theorem accountDelta (ok : Agrees x) (a : Account) (here : a ∈ x.before) :
    {a with
      amount := paid x.miner (initial x) x.base x.reward (entries x) a.address,
      nonce := nonces x a.address + sent a.address (entries x)} ∈ x.after := by
  rw [ok.accounts,← finalCount ok.admitted.ordered]
  exact List.mem_map_of_mem here

#print axioms agreement
#print axioms used
#print axioms accountDelta

end Ghost.BindingFlow.Sample
