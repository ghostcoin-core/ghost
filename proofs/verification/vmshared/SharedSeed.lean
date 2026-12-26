import SharedTrials

namespace Ghost.VMShared

open Ghost.VMFlow
open Ghost.VMStateful (Request Run Local sampleWords isolate inspect)
open Ghost.Rollback (Reference Account View Database project validStart)

-- Start at the transaction's first EVM snapshot. Balances are prepaid,
-- the sender nonce is incremented, the previous log precedes this call
-- and no earlier snapshots are live. A journal prefix below the first
-- snapshot need not be replayed. Code labels are opaque.
def base : Account := {balance := 77,code := 1}
def passiveAccount : Account := {balance := 41,code := 2}
def Trial.payer (t : Trial) : Account := {balance := 4000101 - GasFees.prepay t.offer,nonce := 1}

def Trial.initial (t : Trial) : View where
  objects b :=
    if b = addressLabel 21 then some t.payer
    else if b = addressLabel 22 then some (contract t.program base (start t.program t.gas).world)
    else if b = 0x1031 then some (contract t.passive passiveAccount t.passiveWorld)
    else if b = addressLabel 23 then some {balance := 29}
    else none
  warm b := decide (b ∈ t.program.prepared)
  slots bk :=
    if bk.1 = addressLabel 22 then decide (bk.2 ∈ t.program.warm)
    else if bk.1 = 0x1031 then decide (bk.2 ∈ t.passiveWorld.warm)
    else false
  logs tx := if tx = 0 then [(0,0)] else []
  logSize := 1

def Trial.seed (t : Trial) : Reference := ⟨{ledger := {view := t.initial}},[],0⟩

def probeFrom (db : Database) (address : Nat) : Probe :=
  ⟨((db.journal.ledger.view.objects address).getD {}).balance,revisions db⟩

variable {t : Trial} {tr : Run} {v : View} {amount : Nat} {w : World}

theorem senderDiff : addressLabel 21 ≠ addressLabel 22 := by decide +kernel

theorem seedMirror (t : Trial) :
    Mirror t.program (addressLabel 22) base (start t.program t.gas).world t.initial := by
  refine ⟨?_,?_,fun _ => rfl,rfl,rfl,rfl,fun _ => rfl⟩
  · simp only [Trial.initial,if_neg (Ne.symm senderDiff),↓reduceIte]
  · intro k
    simp only [Trial.initial,↓reduceIte,start]

theorem initialPayer (t : Trial) : (view t.seed).objects (addressLabel 21) = some t.payer := by
  change t.initial.objects (addressLabel 21) = some t.payer
  simp only [Trial.initial,↓reduceIte]

theorem prepared (d : Request) (t : Trial) (same : d.p = t.program) :
    Prepared d base t.payer t.gas t.seed := by
  constructor
  · exact validStart {ledger := {view := t.initial}} 0
  · rw [Request.a,same]
    exact senderDiff
  · rw [same]
    exact initialPayer t
  · rw [Request.a,same]
    exact seedMirror t

theorem peerReady (t : Trial) : Local t.passive 0x1031 passiveAccount t.passiveWorld (view t.seed) :=
  ⟨rfl,fun _ => rfl,fun _ => rfl⟩

theorem targetAddress (checked : Agrees t tr) :
    (t.request tr).b = 0x1031 ∧ (t.request tr).peer.balance = 41 := by
  have observed : (t.request tr).b = 0x1031 := by
    have fixed : (t.request tr).p.peers = [(0x1031,{balance:=41,code:=t.guest})] := rfl
    have seen := checked.execution.route.existsPeer
    rw [fixed] at seen
    by_cases same : (t.request tr).b = 0x1031
    · exact same
    have no : ((t.request tr).b == 0x1031) = false := by simpa using same
    simp [List.lookup,no] at seen
  exact ⟨observed,by rw [Request.peer,observed]; rfl⟩

theorem inspectState (checked : Agrees t tr)
    (held : Kept (t.request tr) base t.payer t.seed amount w v) :
    inspect (t.request tr) v = snapshot t (t.request tr) amount w := by
  obtain ⟨address,value⟩ := targetAddress checked
  have other := held.peer
  rw [address] at other
  have fixed := (peerReady t).preserve other
  rw [inspect,sampleWords (isolate held.caller),held.caller.addresses,held.caller.counter,
    held.caller.size,Nat.add_sub_cancel_left,snapshot,address,sampleWords fixed,value]
  rfl

theorem inspectPayer {db : Database} {outer inner : Bool}
    (held : Kept (t.request tr) base t.payer t.seed amount w db.journal.ledger.view)
    (ids : revisions db = layout (revisions (project t.seed)) outer inner) :
    probeFrom db (t.request tr).p.context.sender = probe t amount outer inner := by
  rw [probeFrom,held.sender,ids]
  rfl

end Ghost.VMShared

#print axioms Ghost.VMShared.senderDiff
#print axioms Ghost.VMShared.seedMirror
#print axioms Ghost.VMShared.initialPayer
#print axioms Ghost.VMShared.prepared
#print axioms Ghost.VMShared.peerReady
#print axioms Ghost.VMShared.targetAddress
#print axioms Ghost.VMShared.inspectState
#print axioms Ghost.VMShared.inspectPayer
