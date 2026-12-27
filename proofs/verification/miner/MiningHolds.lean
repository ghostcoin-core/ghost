import MinerRows

namespace Ghost.Miner

/-- A mining decision reads the connected peer count and initial sync status.
    An absent entry means the node has no callback for that observation.
    The two values describe the worker's reads, not simultaneous network state. -/
def holdPeer (chain : Nat) (peers : Option Nat) : Bool :=
  if chain == 6777973 then peers.getD 0 == 0
  else chain == 6777972 && peers == some 0

def holdSync (chain : Nat) (pending : Option Bool) : Bool :=
  if chain == 6777973 then pending.getD true
  else chain == 6777972 && pending == some true

def mayOffer (chain : Nat) (peers : Option Nat) (pending : Option Bool) : Bool :=
  !(holdPeer chain peers || holdSync chain pending)

/-- The launch worker needs an actual positive peer count and completed
    sync status. This is permission to submit a candidate for sealing only. -/
theorem mainnetOfferIff (peers : Option Nat) (pending : Option Bool) :
    mayOffer 6777973 peers pending = true ↔
    (∃ n, peers = some (n + 1)) ∧ pending = some false := by
  cases peers with
  | none => simp [mayOffer, holdPeer]
  | some n =>
    cases n <;> cases pending with
    | none => simp [mayOffer, holdPeer, holdSync]
    | some b => cases b <;> simp [mayOffer, holdPeer, holdSync]

theorem mainnetNoPeer (pending : Option Bool) :
    mayOffer 6777973 (some 0) pending = false := by
  simp [mayOffer, holdPeer]

theorem mainnetInitialSync (peers : Option Nat) :
    mayOffer 6777973 peers (some true) = false := by
  simp [mayOffer, holdSync]

theorem mainnetMissingStatus (peers : Option Nat) (pending : Option Bool) :
    mayOffer 6777973 none pending = false ∧
    mayOffer 6777973 peers none = false := by
  simp [mayOffer, holdPeer, holdSync]

theorem mainnetReady (n : Nat) :
    mayOffer 6777973 (some (n + 1)) (some false) = true := by
  exact (mainnetOfferIff _ _).mpr ⟨⟨n, rfl⟩, rfl⟩

/-- With both callbacks present, the same observed inputs give the same
    decision on the two public networks. -/
theorem publicMiningAgreement (n : Nat) (pending : Bool) :
    mayOffer 6777973 (some n) (some pending) =
      mayOffer 6777972 (some n) (some pending) := by
  cases n <;> cases pending <;> rfl

theorem isolatedMiningUnaffected (peers : Option Nat) (pending : Option Bool) :
    mayOffer 6777971 peers pending = true ∧
    mayOffer 1337 peers pending = true := by
  simp [mayOffer, holdPeer, holdSync]

def miningChecks : List (Nat × Option Nat × Option Bool × Bool × Bool × Bool) :=
  [6777973, 6777972, 6777971, 1337].flatMap fun chain =>
    [none, some 0, some 1, some 3].flatMap fun peers =>
      [none, some false, some true].map fun pending =>
        (chain, peers, pending, holdPeer chain peers, holdSync chain pending,
          !mayOffer chain peers pending)

/-- Compare all three Go decisions for every input in the chosen grid.
    Equality of lists checks the input set, its order and its outcomes. -/
theorem observedMiningAgreement : observedMiningHolds = miningChecks := by decide

end Ghost.Miner

#print axioms Ghost.Miner.mainnetOfferIff
#print axioms Ghost.Miner.mainnetNoPeer
#print axioms Ghost.Miner.mainnetInitialSync
#print axioms Ghost.Miner.mainnetMissingStatus
#print axioms Ghost.Miner.mainnetReady
#print axioms Ghost.Miner.publicMiningAgreement
#print axioms Ghost.Miner.isolatedMiningUnaffected
#print axioms Ghost.Miner.observedMiningAgreement
