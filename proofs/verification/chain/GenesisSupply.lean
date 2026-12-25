import SupplyEquation
import RetainedRows

namespace Ghost.Supply

open Ghost.Emission
open Ghost.Opening (Holder Wallets totalOf)

-- The test network's genesis constructor, recorded by the compiled node.
-- The allocation projection accepts only the empty map.
def testBalances : Wallets := fun a => (Observed.allocations.lookup a).getD 0

theorem testProfile :
    Observed.genesisHash = 0x7c89bbc7eaa62e1924c31cad47fa0d00228bd1c88af64a720ce7882e2783605f ∧
    Observed.testSchedule = (spacing .fast, initial .fast, floorReward .fast, reward .fast 0) ∧
    Observed.allocations = [] ∧ Observed.genesisTotals = (0, 0, 0) := by decide

theorem noInitialAccount (a : Holder) : testBalances a = 0 := by rfl

theorem noInitialStock (xs : List Holder) : totalOf testBalances xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact (congrArg (testBalances a + ·) ih).trans (by rfl)

variable {xs : List Holder} {n : Nat} {s t : State}

theorem testGenesisEmpty (xs : List Holder) :
    stock xs (genesis testBalances) = 0 ∧
    ((genesis testBalances).pool.incoming, (genesis testBalances).pool.outgoing,
      (genesis testBalances).pool.held) = Observed.genesisTotals := by
  exact ⟨noInitialStock xs, rfl⟩

private theorem testCap (xs : List Holder) : totalOf testBalances xs < 2^255 := by
  rw [noInitialStock]
  decide

/-- Exact supply on every modeled retained branch from the empty test genesis. -/
theorem onlyScheduledSupply (keys : xs.Nodup) (path : Branch .fast xs testBalances n s) :
    s.pool.outgoing ≤ s.pool.incoming ∧ s.pool.held = Escrow.reserve s.slots ∧
    circulating xs s + s.retired = issued .fast n ∧ issued .fast n < 2^128 := by
  obtain ⟨covered, held, supply⟩ := retainedEquation keys (testCap xs) path
  rw [noInitialStock, Nat.zero_add] at supply
  exact ⟨covered, held, supply, issuanceWidth .fast (heightBound path)⟩

theorem accountBoundFromGenesis (keys : xs.Nodup) (path : Branch .fast xs testBalances n s)
    {a : Holder} (inside : a ∈ xs) : s.accounts a + s.retired ≤ issued .fast n := by
  have bound := (oneBalance keys (testCap xs) path inside).1
  rwa [noInitialStock, Nat.zero_add] at bound

/-- Replacing a suffix can change retirements. They account for the entire
difference in circulation when the replacement reaches the same height. -/
theorem replacementFromGenesis (keys : xs.Nodup)
    (left : Branch .fast xs testBalances n s) (right : Branch .fast xs testBalances n t) :
    circulating xs s ≤ circulating xs t ↔ t.retired ≤ s.retired := by
  have := sameHeight keys (testCap xs) left right
  omega

-- A concrete nonempty extension, without mining or assuming a funded address.
theorem firstBlockFromGenesis (a : Holder) :
    Branch .fast [a] testBalances 1
      (payMiner (genesis testBalances) a (implementation .fast 1)) :=
  .append .origin (by decide) (.done _) (by simp)

end Ghost.Supply

#print axioms Ghost.Supply.testProfile
#print axioms Ghost.Supply.noInitialAccount
#print axioms Ghost.Supply.noInitialStock
#print axioms Ghost.Supply.testGenesisEmpty
#print axioms Ghost.Supply.onlyScheduledSupply
#print axioms Ghost.Supply.accountBoundFromGenesis
#print axioms Ghost.Supply.replacementFromGenesis
#print axioms Ghost.Supply.firstBlockFromGenesis
