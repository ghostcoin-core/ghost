import ValueBranch
import GenesisSupply

namespace Ghost.ValueFlow

open Ghost.Opening (Holder Wallets totalOf)
open Ghost.Emission (Profile issued)
open Ghost.Supply
open Ghost.TotalWords (book value held)
open Ghost.AccountJournal (balances)

variable {p : Profile} {xs : List Holder} {start : Wallets} {n : Nat}
    {s t : State} {ps qs : List Op} {m k : Machine}

-- Quantify over the bytes and account fields read back from the two
-- implementations. Retired value remains a trace quantity.
def stockRead (xs : List Holder) (m : Machine) : Option Nat :=
  (TotalWords.hidden m.totals).map fun x =>
    totalOf (balances m.accounts) xs + value x + value (held m.totals)

theorem visible (xs : List Holder) (m : Machine)
    (ok : (book m.totals).outgoing ≤ (book m.totals).incoming) :
    stockRead xs m = some (totalOf (balances m.accounts) xs +
      ((book m.totals).incoming - (book m.totals).outgoing) + (book m.totals).held) := by
  obtain ⟨v,read,eq⟩ := TotalWords.hiddenCovered _ ok
  have amount : value v = (book m.totals).incoming - (book m.totals).outgoing := by omega
  rw [stockRead,read,Option.map_some,amount,(TotalWords.totalsExact _).2.2]

theorem readTotals (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (initial : observe m = view (genesis start)) (path : Trace p xs start n ps s)
    (done : run m ps = some k) :
    value (held k.totals) = Escrow.reserve s.slots ∧ stockRead xs k = some (circulating xs s) := by
  obtain ⟨accounts,pool⟩ := branchLedger keys cap initial path done
  obtain ⟨enough,locked,_⟩ := retainedEquation keys cap (branch path)
  have valid : (book k.totals).outgoing ≤ (book k.totals).incoming := by
    rw [pool]
    exact enough
  constructor
  · rw [(TotalWords.totalsExact _).2.2,pool,locked]
  · rw [visible _ _ valid,accounts,pool,locked]
    rfl

theorem supplyFromWrites (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (initial : observe m = view (genesis start)) (path : Trace p xs start n ps s)
    (done : run m ps = some k) :
    (stockRead xs k).map (· + s.retired) = some (totalOf start xs + issued p n) := by
  rw [(readTotals keys cap initial path done).2,Option.map_some]
  exact congrArg some (retainedEquation keys cap (branch path)).2.2

def empty : Machine := ⟨{},none⟩

theorem emptyMatches : observe empty = view (genesis testBalances) := by
  change View.mk (balances {}) (book none) = _
  rw [TotalWords.initial]
  rfl

theorem testLimit (xs : List Holder) : totalOf testBalances xs < 2^255 := by
  rw [noInitialStock]
  decide

theorem testRun (keys : xs.Nodup) (path : Trace .fast xs testBalances n ps s) :
    ∃ m, run empty ps = some m ∧ observe m = view s :=
  branchRun keys (testLimit xs) emptyMatches path

theorem fromTestGenesis (keys : xs.Nodup) (path : Trace .fast xs testBalances n ps s)
    (done : run empty ps = some m) :
    value (held m.totals) = Escrow.reserve s.slots ∧
    (stockRead xs m).map (· + s.retired) = some (issued .fast n) := by
  refine ⟨(readTotals keys (testLimit xs) emptyMatches path done).1,?_⟩
  have eq := supplyFromWrites keys (testLimit xs) emptyMatches path done
  rwa [noInitialStock,Nat.zero_add] at eq

theorem allBranches (keys : xs.Nodup) (path : Branch .fast xs testBalances n s) :
    ∃ ps m, Trace .fast xs testBalances n ps s ∧ run empty ps = some m ∧
      observe m = view s ∧ (stockRead xs m).map (· + s.retired) = some (issued .fast n) := by
  obtain ⟨_,p⟩ := code path
  obtain ⟨_,done,eq⟩ := testRun keys p
  exact ⟨_,_,p,done,eq,(fromTestGenesis keys p done).2⟩

theorem replacement (keys : xs.Nodup) (left : Trace .fast xs testBalances n ps s)
    (right : Trace .fast xs testBalances n qs t)
    (l : run empty ps = some m) (r : run empty qs = some k) :
    (stockRead xs m).map (· + s.retired) = (stockRead xs k).map (· + t.retired) :=
  (fromTestGenesis keys left l).2.trans (fromTestGenesis keys right r).2.symm

#print axioms visible
#print axioms readTotals
#print axioms supplyFromWrites
#print axioms emptyMatches
#print axioms testLimit
#print axioms testRun
#print axioms fromTestGenesis
#print axioms allBranches
#print axioms replacement

end Ghost.ValueFlow
