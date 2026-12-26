import SettlementHead
import IntrinsicAuth

namespace Ghost.BlockSettlement

open Ghost.Opening (Holder)
open Ghost.Supply (State)

-- Test-network fixture. Charge the ordinary account scheme with empty
-- calldata and no access list. None of the receipt totals is used here.
def plainCost : Option Nat := do
  let extra ← Intrinsic.extra .account TxGate.nodeGhostSchemeMLDSA44
  Intrinsic.projected .call ⟨0,0,0,0⟩ extra

theorem accountCost : plainCost = some 83744 := by decide

def plain (payer recipient : Holder) (amount limit priority room base : Nat) : Transfer :=
  ⟨payer,recipient,⟨limit,base + room,priority,base,amount⟩,
    ⟨limit - plainCost.getD 0,0⟩,.success⟩

theorem counterZero (o : GasFees.Offer) (n : Nat) (room : n ≤ o.limit) :
    GasFees.charged o ⟨o.limit - n,0⟩ = n := by
  rw [GasFees.charged,GasFees.remaining,GasFees.refundExact,GasFees.gasUsed]
  simp only [Nat.zero_min,Nat.add_zero]
  exact Nat.sub_sub_self room

theorem chargedPlain (a b : Holder) (v limit tip room base : Nat) (funded : 83744 ≤ limit) :
    cost (plain a b v limit tip room base) = 83744 := by
  unfold cost plain
  rw [accountCost]
  exact counterZero ⟨limit,base+room,tip,base,v⟩ 83744 funded

structure Event where
  label : Nat
  parent : Nat
  prior : Nat
  priorHeight : Nat
  head : Nat
  height : Nat
  difficulty : Nat
  parentWork : Nat
  priorWork : Nat
  storedWork : Nat
  base : Nat
  limit : Nat
  used : Nat
  beneficiary : Holder
  transfers : List Transfer
  cumulative : List Nat
  accounts : List Nat
  selectedAccounts : List Nat

-- Only equality of labels is used. Zero in the trace identifies genesis.
def anchor (n : Nat) := if n = 0 then Supply.Observed.genesisHash else n

def ticket (r : Record) := if r.success then r.cumulative else 0

-- This comparison accepts exactly the stored sequence of successful
-- transfer receipts. Their typed envelope and empty logs are checked in Go.
def matched (e : Event) (xs : List Nat) := if xs = e.cumulative then e.label else 0

def input (e : Event) : Import.Candidate where
  items := items ticket e.transfers
  settings := {}
  headerOK := true
  london := true
  engineReject := false
  uncleHash := (0,0)
  txHash := (e.label,e.label)
  withdrawalsHash := none
  withdrawalRoot := none
  blobGas := none
  parentState := true
  parentBlock := true
  stop := false
  banned := false
  opens := true
  gas := e.used
  bloom := 0
  receipts := e.label
  bloomOf := fun _ => 0
  rootOf := matched e
  policy := false
  roots := ⟨fun _ => some 0,fun _ => 0,false⟩
  stateRoot := (e.label,e.label)
  setHead := true

def storedBlock (e : Event) : Storage.Block :=
  ⟨e.height,e.label,anchor e.parent,e.difficulty,e.label,e.label,
    matched e (input e).process.out.receipts,[]⟩

def beforeStore (e : Event) : Storage.Store := fun key =>
  if key = ⟨.td,some e.priorHeight,anchor e.prior⟩ then some e.priorWork else none

def projected (e : Event) : Choice.Step where
  store := ⟨storedBlock e,some e.parentWork,false,true,none,e.label,.archive,none,
    ⟨0,0,0,0,0,none,none,none,[]⟩⟩
  pub := ⟨e.label,e.label,anchor e.parent,anchor e.prior,[],false,none,none,
    e.head == e.label,none,[],[]⟩
  prior := beforeStore e
  after := Storage.install (beforeStore e) (Storage.blockBatch (storedBlock e) e.parentWork)
  height := e.priorHeight
  retain := none
  draw := false

def frame (e : Event) : Frame :=
  ⟨e.transfers,e.beneficiary,e.base,e.limit,ticket,matched e,fun _ => e.label,input e,projected e⟩

theorem acknowledged (e : Event) :
    Storage.visible (projected e).prior (projected e).after
      (Storage.writeBlockWithState (projected e).store) := by
  intro _ _ _
  rfl

theorem observes (e : Event) (width : e.limit < 2^64)
    (comparison : (Choice.nodeChoice (Choice.race (projected e))).pick =
      some (e.head == e.label)) : Observed (frame e) := by
  refine ⟨⟨⟨rfl,rfl,?_,?_⟩,List.nodup_nil,acknowledged e⟩,rfl,rfl,rfl,rfl,rfl,width⟩
  · exact (rfl : (none : Option Nat) = none)
  · intro _
    exact comparison

#print axioms accountCost
#print axioms counterZero
#print axioms chargedPlain
#print axioms acknowledged
#print axioms observes

end Ghost.BlockSettlement
