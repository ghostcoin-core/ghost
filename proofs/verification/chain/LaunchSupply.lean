import LaunchSteps
import GenesisSupply

namespace Ghost.Supply

open Ghost.Emission
open Ghost.Opening (Holder Wallets totalOf)

def launchBalances : Wallets := fun a => (Observed.launchAllocations.lookup a).getD 0

theorem launchProfile :
    Observed.launchRule = (11, 6, 6000) ∧ Observed.launchNetwork = 6777973 ∧
    Observed.launchAllocations = [] ∧ Observed.launchTotals = (0, 0, 0) ∧
    Observed.launchSchedule = (spacing .fast, initial .fast, floorReward .fast, reward .fast 0) :=
  by decide

theorem launchEmpty (xs : List Holder) :
    stock xs (genesis launchBalances) = 0 ∧
    ((genesis launchBalances).pool.incoming, (genesis launchBalances).pool.outgoing,
      (genesis launchBalances).pool.held) = Observed.launchTotals :=
  testGenesisEmpty xs

theorem launchNoAllocation (a : Holder) : launchBalances a = 0 := by rfl

/-- The historical launch projection agrees with the empty initial book.
    On every modeled retained branch all stock originates in scheduled
    rewards, including private amounts and escrow. -/
theorem launchIssuance {xs : List Holder} {n : Nat} {s : State}
    (keys : xs.Nodup) (path : Branch .fast xs launchBalances n s) :
    s.pool.outgoing ≤ s.pool.incoming ∧ s.pool.held = Escrow.reserve s.slots ∧
    circulating xs s + s.retired = issued .fast n ∧ issued .fast n < 2^128 :=
  onlyScheduledSupply keys path

theorem launchAccountBound {xs : List Holder} {n : Nat} {s : State} {a : Holder}
    (keys : xs.Nodup) (path : Branch .fast xs launchBalances n s) (inside : a ∈ xs) :
    s.accounts a + s.retired ≤ issued .fast n :=
  accountBoundFromGenesis keys path inside

def sampleHeaders : List Anchor :=
  Observed.sampleBranch.map fun (h, m, id) => ⟨h, m, id⟩

def sampleBlock : Anchor :=
  ⟨Observed.sampleSelection.1, Observed.sampleSelection.2.1, Observed.sampleSelection.2.2⟩

-- The node traverses parent links backwards. Check the full historical
-- prefix at each height, including all ten unknown initial medians.
def sampleWindows : List (List Nat × Option Nat) :=
  let windows := (List.range 20).map fun i => (Observed.sampleTimes.take (i+1)).reverse
  windows.zip (List.replicate 10 none ++ sampleHeaders.map (some ∘ Anchor.median))

theorem sampleMedians :
    Observed.sampleTimes.length = 20 ∧ sampleHeaders.length = 10 ∧
    sampleWindows.length = 20 ∧
    ∀ row ∈ sampleWindows, parentMedian row.1 = row.2 := by
  have checked : sampleWindows.all (fun row => medianMatches row.1 row.2) = true := by decide
  exact ⟨by decide, by decide, by decide, fun row mem =>
    (medianMatchesExactly _ _).mp (List.all_eq_true.mp checked row mem)⟩

-- Ten through twenty raw headers contain zero through ten known
-- medians. Keep the successful prefix lengths and heights per time.
def acceptedPrefixes (time : Nat) : List (Nat × Nat) :=
  (List.range 11).filterMap fun n =>
    (selectAnchor time (sampleHeaders.take n)).map fun b => (n + 10, b.height)

def boundaryTimes : List Nat :=
  sampleHeaders.flatMap fun b => [b.median - 1, b.median, b.median + 1]

theorem sampleBoundaries :
    boundaryTimes.length = 30 ∧ boundaryTimes.Nodup ∧
    boundaryTimes.map (fun t => (t, acceptedPrefixes t)) = Observed.sampleCrossings ∧
    (Observed.sampleCrossings.flatMap Prod.snd).length = 30 ∧
    ((Observed.sampleCrossings.flatMap Prod.snd).map Prod.snd).eraseDups =
      [971723, 971724, 971725, 971726] := by
  decide

-- Compare the actual command's selection with the independent projection
-- of all known eleven-header windows, including the first and last.
theorem launchExample :
    selectAnchor Observed.sampleTime sampleHeaders = some sampleBlock ∧
    sampleBlock.height = 971726 ∧ sampleBlock.median = Observed.sampleTime ∧
    sampleBlock.block = 0x000000000000000000016d36071ca9aa47d17c5115d3bd4093b8d5a0c3b42b96 ∧
    Observed.sampleDepth = 6 ∧ Observed.sampleTimestamp = sampleBlock.median + 6000 ∧
    Observed.sampleGenesis = 0xd5f2a2f5974b3517c16a6a0a4fb2f95ecf9af0b00c996cc604b572f59969e3a0 :=
  by decide

theorem launchNotEarly :
    selectAnchor Observed.sampleTime sampleHeaders.dropLast = none ∧
    selectAnchor (Observed.sampleTime + 1) sampleHeaders = none ∧
    selectAnchor Observed.sampleTime (sampleHeaders.drop 4) = none := by decide

-- The time gate is a necessary condition for startup. The model
-- assumes validated inputs and does not replace the remaining checks.
def launchSelection (time now : Nat) (release : Bool) (tips : List BitcoinTip) : Option Anchor :=
  if time ≠ 0 ∧ time ≤ now ∧ release = true then chooseAnchor time tips else none

theorem unscheduled (now : Nat) (release : Bool) (tips : List BitcoinTip) :
    launchSelection Observed.frozenTime now release tips = none := by
  simp [launchSelection, Observed.frozenTime]

theorem launchRequiresEvidence {time now : Nat} {release : Bool}
    {tips : List BitcoinTip} {b : Anchor}
    (ok : launchSelection time now release tips = some b) :
    0 < time ∧ time ≤ now ∧ release = true ∧ leaders tips ≠ [] ∧
    ∀ t ∈ leaders tips, selectAnchor time t.branch = some b := by
  unfold launchSelection at ok
  split at ok
  · next ready => exact ⟨Nat.pos_of_ne_zero ready.1, ready.2.1, ready.2.2, heaviestAgree ok⟩
  · contradiction

-- A concrete successful comparison and the exact five-confirmation
-- refusal on an equally weighted competing tip. The time is historical.
theorem historicalAgreement :
    launchSelection Observed.sampleTime Observed.sampleTimestamp true [⟨1, sampleHeaders⟩] =
      some sampleBlock ∧
    launchSelection Observed.sampleTime Observed.sampleTimestamp true
      [⟨1, sampleHeaders⟩, ⟨1, sampleHeaders.dropLast⟩] = none ∧
    launchSelection Observed.sampleTime Observed.sampleTimestamp true
      [⟨1, sampleHeaders.dropLast⟩, ⟨2, sampleHeaders⟩] = some sampleBlock := by decide

end Ghost.Supply

#print axioms Ghost.Supply.launchProfile
#print axioms Ghost.Supply.launchEmpty
#print axioms Ghost.Supply.launchNoAllocation
#print axioms Ghost.Supply.launchIssuance
#print axioms Ghost.Supply.launchAccountBound
#print axioms Ghost.Supply.sampleMedians
#print axioms Ghost.Supply.sampleBoundaries
#print axioms Ghost.Supply.launchExample
#print axioms Ghost.Supply.launchNotEarly
#print axioms Ghost.Supply.unscheduled
#print axioms Ghost.Supply.launchRequiresEvidence
#print axioms Ghost.Supply.historicalAgreement
