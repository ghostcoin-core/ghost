import MinerLayout

namespace Ghost.Miner

/-- Hardcoded or configured trusted checkpoint (`params/types/ctypes/types.go`). -/
structure TrustedCheckpoint where
  sectionIndex : Nat
  sectionHead : Nat
  deriving DecidableEq, Repr

/-- Checkpoint oracle configuration (`eth/ethconfig/checkpoint.go`). -/
structure CheckpointOracle where
  threshold : Nat
  deriving DecidableEq, Repr

/-- Checkpoint fields that may appear in a TOML node configuration. -/
structure NodeCheckpointConfig where
  syncFromCheckpoint : Option Bool
  checkpoint : Option TrustedCheckpoint
  oracle : Option CheckpointOracle
  deriving DecidableEq, Repr

/-- Checkpoint fields that may appear in a chain configuration. -/
structure ChainCheckpointConfig where
  trustedCheckpoint : Option TrustedCheckpoint
  trustedOracle : Option CheckpointOracle
  deriving DecidableEq, Repr

/-- Node build variant: `ghostrelease` (`checkpoint_release.go`) vs
    `!ghostrelease` (`checkpoint.go`). -/
inductive BuildMode where
  | release
  | nonRelease
  deriving DecidableEq, Repr

inductive ConfigError where
  | checkpointConfiguredInRelease
  | chainCheckpointConfiguredInRelease
  deriving DecidableEq, Repr

def checkpointsAllowed : BuildMode → Bool
  | .release => nodeReleaseCheckpointsAllowed
  | .nonRelease => nodeDevCheckpointsAllowed

/-- Exact model of `Config.setCheckpointSettings` in `checkpoint.go` and
    `checkpoint_release.go`. -/
def setCheckpointSettings (mode : BuildMode) (cfg : NodeCheckpointConfig) :
    Except ConfigError NodeCheckpointConfig :=
  match mode with
  | .release =>
    if cfg.syncFromCheckpoint.isSome || cfg.checkpoint.isSome || cfg.oracle.isSome then
      .error .checkpointConfiguredInRelease
    else
      .ok ⟨none, none, none⟩
  | .nonRelease =>
    .ok cfg

/-- Exact model of `Config.SyncCheckpoint` in `checkpoint.go` and
    `checkpoint_release.go`. -/
def syncCheckpoint (mode : BuildMode) (cfg : NodeCheckpointConfig)
    (chain : ChainCheckpointConfig) : Except ConfigError (Option TrustedCheckpoint) :=
  match setCheckpointSettings mode cfg with
  | .error e => .error e
  | .ok stored =>
    match mode with
    | .release =>
      if chain.trustedCheckpoint.isSome || chain.trustedOracle.isSome then
        .error .chainCheckpointConfiguredInRelease
      else
        .ok none
    | .nonRelease =>
      match stored.checkpoint with
      | some cp => .ok (some cp)
      | none => .ok chain.trustedCheckpoint

/-- Checkpoint block number formula (`eth/handler.go` line 239). -/
def checkpointHeight (cp : TrustedCheckpoint) : Nat :=
  (cp.sectionIndex + 1) * nodeCHTFrequency - 1

/-- Active `(checkpointNumber, checkpointHash)` pair installed on `handler`. -/
def activePin : Option TrustedCheckpoint → Nat × Nat
  | none => (0, 0)
  | some cp => (checkpointHeight cp, cp.sectionHead)

structure PeerHeader where
  number : Nat
  hash : Nat
  deriving DecidableEq, Repr

inductive ChallengeResult where
  | accept
  | rejectUnsynced
  | rejectTooManyHeaders
  | rejectHashMismatch
  deriving DecidableEq, Repr

/-- Exact model of the peer checkpoint challenge in `eth/handler.go` lines 578-618. -/
def checkCheckpointChallenge (cpHash : Nat) (snapSync : Bool)
    (headers : List PeerHeader) : ChallengeResult :=
  if cpHash = 0 then
    .accept
  else
    match headers with
    | [] => if snapSync then .rejectUnsynced else .accept
    | [h] => if h.hash = cpHash then .accept else .rejectHashMismatch
    | _ :: _ :: _ => .rejectTooManyHeaders

inductive SyncKind where
  | full
  | snap
  | light
  deriving DecidableEq, Repr

/-- Remote head floor check in `eth/downloader/downloader.go` line 768. -/
def checkRemoteHead (mode : SyncKind) (cpNumber remoteHeadNum : Nat) : Bool :=
  match mode with
  | .full => true
  | .snap | .light => decide (remoteHeadNum ≥ cpNumber)

/-- Propagated-block gate in `eth/handler.go` line 296. -/
def allowPropagatedBlock (currentHeadNum cpNumber : Nat) : Bool :=
  decide (currentHeadNum ≥ cpNumber)

/-- Explicit required-block hash challenge in `eth/handler.go` lines 630-664. -/
def checkRequiredBlock (wantNum wantHash : Nat) (headers : List PeerHeader) : Bool :=
  match headers with
  | [] => true
  | [h] => decide (h.number = wantNum ∧ h.hash = wantHash)
  | _ :: _ :: _ => false

theorem layoutCheckpointRules :
    nodeDevCheckpointsAllowed = true ∧
    nodeReleaseCheckpointsAllowed = false ∧
    nodeDevCheckpointFieldCount = 3 ∧
    nodeReleaseCheckpointFieldCount = 0 ∧
    nodeReleaseRefusesAllCheckpoints = true ∧
    nodeCHTFrequency = 32768 ∧
    handlerEnforcesCheckpointHash = true := by
  decide

/-- A release build refuses any configuration file that names any checkpoint
    setting, whatever its value (including `SyncFromCheckpoint = false`). -/
theorem releaseForbidsConfigCheckpoint (cfg : NodeCheckpointConfig)
    (hset : cfg.syncFromCheckpoint.isSome = true ∨
            cfg.checkpoint.isSome = true ∨
            cfg.oracle.isSome = true) :
    setCheckpointSettings .release cfg = .error .checkpointConfiguredInRelease := by
  unfold setCheckpointSettings
  have hor : (cfg.syncFromCheckpoint.isSome || cfg.checkpoint.isSome || cfg.oracle.isSome) = true := by
    rcases hset with h | h | h <;> simp [h]
  simp [hor]

/-- A release build refuses any chain configuration that carries a trusted
    checkpoint or checkpoint oracle. -/
theorem releaseForbidsChainCheckpoint (chain : ChainCheckpointConfig)
    (hset : chain.trustedCheckpoint.isSome = true ∨ chain.trustedOracle.isSome = true) :
    syncCheckpoint .release ⟨none, none, none⟩ chain =
      .error .chainCheckpointConfiguredInRelease := by
  unfold syncCheckpoint setCheckpointSettings
  have hor : (chain.trustedCheckpoint.isSome || chain.trustedOracle.isSome) = true := by
    rcases hset with h | h <;> simp [h]
  simp [hor]

/-- Any accepted release configuration resolves to no checkpoint at all, so the
    node can only sync by verifying the chain from genesis. -/
theorem releaseForcesGenesisOnly (cfg : NodeCheckpointConfig)
    (chain : ChainCheckpointConfig) (cp : Option TrustedCheckpoint)
    (hok : syncCheckpoint .release cfg chain = .ok cp) :
    cp = none ∧ activePin cp = (0, 0) := by
  unfold syncCheckpoint setCheckpointSettings at hok
  split at hok
  · cases hok
  · dsimp only at hok
    split at hok
    · cases hok
    · simp only [Except.ok.injEq] at hok
      subst hok
      exact ⟨rfl, rfl⟩

/-- On a non-release network with a configured checkpoint (explicit or on the
    chain configuration), `SyncCheckpoint` never silently drops it, and prefers
    the explicit node checkpoint over the chain's. -/
theorem nonReleaseNeverDropsConfigured (cfg : NodeCheckpointConfig)
    (chain : ChainCheckpointConfig) (cp : TrustedCheckpoint) :
    (cfg.checkpoint = some cp →
      syncCheckpoint .nonRelease cfg chain = .ok (some cp)) ∧
    (cfg.checkpoint = none → chain.trustedCheckpoint = some cp →
      syncCheckpoint .nonRelease cfg chain = .ok (some cp)) := by
  constructor
  · intro h
    simp [syncCheckpoint, setCheckpointSettings, h]
  · intro h1 h2
    simp [syncCheckpoint, setCheckpointSettings, h1, h2]

/-- Every checkpoint height lies at least `CHTFrequency - 1` above genesis
    (never colliding with height 0). -/
theorem checkpointHeightAboveGenesis (cp : TrustedCheckpoint) :
    checkpointHeight cp ≥ nodeCHTFrequency - 1 ∧ checkpointHeight cp > 0 := by
  unfold checkpointHeight nodeCHTFrequency
  omega

theorem checkpointHeightStrictMono (cp1 cp2 : TrustedCheckpoint)
    (hlt : cp1.sectionIndex < cp2.sectionIndex) :
    checkpointHeight cp1 < checkpointHeight cp2 := by
  unfold checkpointHeight nodeCHTFrequency
  omega

theorem checkpointHeightInjective (cp1 cp2 : TrustedCheckpoint)
    (heq : checkpointHeight cp1 = checkpointHeight cp2) :
    cp1.sectionIndex = cp2.sectionIndex := by
  unfold checkpointHeight nodeCHTFrequency at heq
  omega

/-- A conflicting header at a pinned checkpoint height is unconditionally
    refused, regardless of whether snap sync is active. -/
theorem conflictingCheckpointHeaderRefused (cpHash : Nat) (snapSync : Bool)
    (h : PeerHeader) (hnz : cpHash ≠ 0) (hdiff : h.hash ≠ cpHash) :
    checkCheckpointChallenge cpHash snapSync [h] = .rejectHashMismatch := by
  simp [checkCheckpointChallenge, hnz, hdiff]

/-- Returning multiple headers to a checkpoint challenge is unconditionally
    refused. -/
theorem multiHeaderCheckpointRefused (cpHash : Nat) (snapSync : Bool)
    (h1 h2 : PeerHeader) (rest : List PeerHeader) (hnz : cpHash ≠ 0) :
    checkCheckpointChallenge cpHash snapSync (h1 :: h2 :: rest) = .rejectTooManyHeaders := by
  simp [checkCheckpointChallenge, hnz]

/-- During snap sync with an active checkpoint, an unsynced peer returning no
    header is unconditionally refused. -/
theorem unsyncedPeerRefusedInSnapSync (cpHash : Nat) (hnz : cpHash ≠ 0) :
    checkCheckpointChallenge cpHash true [] = .rejectUnsynced := by
  simp [checkCheckpointChallenge, hnz]

/-- During snap sync with a pinned non-zero checkpoint hash, the challenge
    accepts a peer response if and only if it delivers a single header whose
    hash equals the pinned checkpoint hash. -/
theorem snapCheckpointAcceptsIffExact (cpHash : Nat) (headers : List PeerHeader)
    (hnz : cpHash ≠ 0) :
    checkCheckpointChallenge cpHash true headers = .accept ↔
      ∃ h, headers = [h] ∧ h.hash = cpHash := by
  unfold checkCheckpointChallenge
  simp only [hnz, ↓reduceIte]
  cases headers with
  | nil => simp
  | cons h rest =>
    cases rest with
    | nil =>
      by_cases heq : h.hash = cpHash
      · simp [heq]
      · simp [heq]
    | cons h2 tail =>
      simp

/-- In snap or light sync, `fetchHead` refuses any peer advertising a head
    below the checkpoint number. -/
theorem remoteHeadBelowCheckpointRefused (cp : TrustedCheckpoint) (remoteHeadNum : Nat)
    (hlt : remoteHeadNum < checkpointHeight cp) :
    checkRemoteHead .snap (checkpointHeight cp) remoteHeadNum = false ∧
    checkRemoteHead .light (checkpointHeight cp) remoteHeadNum = false := by
  constructor <;> simp [checkRemoteHead, Nat.not_le.mpr hlt]

/-- Propagated blocks are refused while the local head is still below the
    pinned checkpoint number. -/
theorem propagatedBlockHeldBeforeCheckpoint (currentHeadNum cpNumber : Nat)
    (hlt : currentHeadNum < cpNumber) :
    allowPropagatedBlock currentHeadNum cpNumber = false := by
  simp [allowPropagatedBlock, Nat.not_le.mpr hlt]

/-- End-to-end checkpoint pinning guarantee: on any configured network where a
    non-zero checkpoint `cp` is selected, it pins the exact section height and
    block hash, cannot be silently bypassed by an unsynced or below-checkpoint
    snap peer, holds propagated blocks below `checkpointHeight cp`, and
    unconditionally refuses any conflicting header at the checkpoint height. -/
theorem configuredCheckpointEnforcedEndToEnd
    (cfg : NodeCheckpointConfig) (chain : ChainCheckpointConfig)
    (cp : TrustedCheckpoint)
    (hpin : cfg.checkpoint = some cp ∨ (cfg.checkpoint = none ∧ chain.trustedCheckpoint = some cp))
    (hnz : cp.sectionHead ≠ 0) :
    syncCheckpoint .nonRelease cfg chain = .ok (some cp) ∧
    activePin (some cp) = ((cp.sectionIndex + 1) * nodeCHTFrequency - 1, cp.sectionHead) ∧
    (∀ h : PeerHeader, h.hash ≠ cp.sectionHead →
      ∀ snapSync, checkCheckpointChallenge cp.sectionHead snapSync [h] = .rejectHashMismatch) ∧
    (∀ remoteHead < checkpointHeight cp,
      checkRemoteHead .snap (checkpointHeight cp) remoteHead = false) ∧
    (∀ localHead < checkpointHeight cp,
      allowPropagatedBlock localHead (checkpointHeight cp) = false) := by
  have hsync : syncCheckpoint .nonRelease cfg chain = .ok (some cp) := by
    cases hpin with
    | inl h => exact (nonReleaseNeverDropsConfigured cfg chain cp).1 h
    | inr h => exact (nonReleaseNeverDropsConfigured cfg chain cp).2 h.1 h.2
  refine ⟨hsync, rfl, ?_, ?_, ?_⟩
  · intro h hdiff snapSync
    exact conflictingCheckpointHeaderRefused cp.sectionHead snapSync h hnz hdiff
  · intro remoteHead hlt
    exact (remoteHeadBelowCheckpointRefused cp remoteHead hlt).1
  · intro localHead hlt
    exact propagatedBlockHeldBeforeCheckpoint localHead (checkpointHeight cp) hlt

/-- Any conflicting header or multi-header reply for a required block number is
    unconditionally refused. -/
theorem requiredBlockConflictRefused (wantNum wantHash : Nat) (h : PeerHeader)
    (hbad : h.number ≠ wantNum ∨ h.hash ≠ wantHash) :
    checkRequiredBlock wantNum wantHash [h] = false := by
  unfold checkRequiredBlock
  simp only [decide_eq_false_iff_not, not_and]
  cases hbad with
  | inl hn => intro hEq; exact absurd hEq hn
  | inr hh => intro _; exact hh

end Ghost.Miner

#print axioms Ghost.Miner.layoutCheckpointRules
#print axioms Ghost.Miner.releaseForbidsConfigCheckpoint
#print axioms Ghost.Miner.releaseForbidsChainCheckpoint
#print axioms Ghost.Miner.releaseForcesGenesisOnly
#print axioms Ghost.Miner.nonReleaseNeverDropsConfigured
#print axioms Ghost.Miner.checkpointHeightAboveGenesis
#print axioms Ghost.Miner.checkpointHeightStrictMono
#print axioms Ghost.Miner.checkpointHeightInjective
#print axioms Ghost.Miner.conflictingCheckpointHeaderRefused
#print axioms Ghost.Miner.multiHeaderCheckpointRefused
#print axioms Ghost.Miner.unsyncedPeerRefusedInSnapSync
#print axioms Ghost.Miner.snapCheckpointAcceptsIffExact
#print axioms Ghost.Miner.remoteHeadBelowCheckpointRefused
#print axioms Ghost.Miner.propagatedBlockHeldBeforeCheckpoint
#print axioms Ghost.Miner.configuredCheckpointEnforcedEndToEnd
#print axioms Ghost.Miner.requiredBlockConflictRefused
