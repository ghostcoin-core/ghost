import KeySchedule
import CacheLifecycle
import HeaderVerify
import RandomXRows

namespace Ghost.RandomX

/-- Verify every live `SeedHeight` observation matches `seedHeight` and `seedHeightMask64`. -/
def checkSeedRow (r : Nat × Nat × Nat × Nat) : Bool :=
  let (e, l, h, got) := r
  seedHeight e l h == got &&
  (seedHeightMask64 (UInt64.ofNat e) (UInt64.ofNat l) (UInt64.ofNat h)).toNat == got

theorem observedSeeds_match :
    observedSeeds.length = 28 ∧ observedSeeds.all checkSeedRow = true := by
  decide

/-- Replay the exact protected-recent cache sequence recorded from live `cacheSet`. -/
def protectedReplayStep (s : CacheState) (kid : Nat) : CacheState :=
  step (step s (.acquire kid)) (.release kid)

def checkProtectedTrace : CacheState → List (Nat × Nat × Bool × Bool × Nat × Nat) → Bool
  | _, [] => true
  | s, (kid, cnt, hot, older, b, f) :: rest =>
    let s' := protectedReplayStep s kid
    (s'.entries.length == cnt &&
     hasKey s'.entries 1 == hot &&
     hasKey s'.entries 2 == older &&
     s'.builds == b &&
     s'.frees == f) &&
    checkProtectedTrace s' rest

def protectedStart : CacheState :=
  step (CacheState.init maxCaches) (.protect [1, 2])

theorem observedProtectedCache_match :
    observedProtectedCache.length = 8 ∧
    checkProtectedTrace protectedStart observedProtectedCache = true := by
  decide

/-- Replay the plain-LRU eviction sequence `[1, 2, 3, 1, 4]` against `cacheSet`. -/
def plainLRUFinal : CacheState :=
  run (CacheState.init maxCaches)
    [.acquire 1, .release 1, .acquire 2, .release 2, .acquire 3, .release 3,
     .acquire 1, .release 1, .acquire 4, .release 4]

theorem observedPlainLRU_match :
    (plainLRUFinal.entries.length,
     hasKey plainLRUFinal.entries 1,
     hasKey plainLRUFinal.entries 2,
     hasKey plainLRUFinal.entries 3,
     hasKey plainLRUFinal.entries 4) = observedPlainLRU := by
  decide

/-- Verify every live `ghostrules.SealValid` boundary observation. -/
def checkSealRow (r : Nat × Nat × Bool) : Bool :=
  let (v, d, ok) := r
  sealValid v d == ok

set_option exponentiation.threshold 512 in
theorem observedSeals_match :
    observedSeals.length = 24 ∧ observedSeals.all checkSealRow = true := by
  decide +kernel

/-- Verify every live `VerifyUncles` observation. -/
def checkUncleRow (r : Nat × Bool) : Bool :=
  verifyUncles r.1 == r.2

theorem observedUncles_match :
    observedUncles.length = 3 ∧ observedUncles.all checkUncleRow = true := by
  decide

/-- Verify every live `sealDelay` observation. -/
def checkSealDelayRow (r : Nat × Nat × Nat) : Bool :=
  let (ts, now, d) := r
  sealDelaySeconds futureDrift ts now == d

theorem observedSealDelays_match :
    observedSealDelays.length = 7 ∧ observedSealDelays.all checkSealDelayRow = true := by
  decide

/-- Context and parent matching the live `verifyHeader` test fixture in `record_test.go`. -/
def observedParent : Header :=
  { parentHash       := 0
    uncleHash        := 10
    difficulty       := observedExpectedDiff
    number           := 0
    gasLimit         := observedParentGas
    gasUsed          := 14500000
    time             := observedParentTime
    extraLen         := 0
    mixDigest        := 0
    baseFee          := some initialBaseFee
    withdrawalsHash  := none
    blobGasUsed      := none
    excessBlobGas    := none
    parentBeaconRoot := none
    coinTreeRoot     := some 1
    dataTreeRoot     := some 2
    dataMarkerRoot   := some 3
    coinLookupRoot   := some 4
    dataLookupRoot   := some 5
    coinMarkerRoot   := some 6
    lookupDigest     := some 7 }

def observedCtx : VerifyContext :=
  { parentHash         := 1
    now                := observedNow
    futureDrift        := futureDrift
    expectedDifficulty := observedExpectedDiff
    london             := true
    parentLondon       := true
    expectedBaseFee    := observedExpectedBaseFee
    emptyUncleHash     := 10 }

def checkHeaderRow (r : ObservedHeaderRow) : Bool :=
  verifyHeader observedCtx observedParent r.toHeader false 0 == r.observed

theorem observedHeaderChecks_match :
    observedHeaderChecks.length = 20 ∧ observedHeaderChecks.all checkHeaderRow = true := by
  decide

theorem observedHeaderRow_sound {r : ObservedHeaderRow} (hr : r ∈ observedHeaderChecks) :
    verifyHeader observedCtx observedParent r.toHeader false 0 = r.observed := by
  exact of_decide_eq_true (List.all_eq_true.mp observedHeaderChecks_match.2 r hr)

end Ghost.RandomX

#print axioms Ghost.RandomX.observedSeeds_match
#print axioms Ghost.RandomX.observedProtectedCache_match
#print axioms Ghost.RandomX.observedPlainLRU_match
#print axioms Ghost.RandomX.observedSeals_match
#print axioms Ghost.RandomX.observedUncles_match
#print axioms Ghost.RandomX.observedSealDelays_match
#print axioms Ghost.RandomX.observedHeaderChecks_match
#print axioms Ghost.RandomX.observedHeaderRow_sound
