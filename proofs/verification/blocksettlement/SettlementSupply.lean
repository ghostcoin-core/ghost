import SettlementPath

namespace Ghost.BlockSettlement

open Ghost.Opening (Holder Wallets totalOf)
open Ghost.Supply (State)
open Ghost.ValueFlow (Machine run empty)
open Ghost.AccountJournal (balances)
open Ghost.Emission (issued)

variable {keys : List Holder} {s : State} {tip work initial : Nat}
    {f : Frame} {fs : List Frame} {m : Machine}

theorem supply (distinct : keys.Nodup) (path : Path keys initial fs tip work s) :
    totalOf s.accounts keys + burned fs = issued .fast fs.length := by
  have amount := (ValueFlow.fromGenesis distinct (programTrace distinct path)).2.1
  rw [Supply.stock,(emptyPool path).1,recordedFees path] at amount
  exact amount

theorem fits (distinct : keys.Nodup) (path : Path keys initial fs tip work s) :
    burned fs ≤ issued .fast fs.length ∧ issued .fast fs.length < 2^128 := by
  have eq := supply distinct path
  exact ⟨by omega,Emission.issuanceWidth _ (ValueFlow.chainHeight (programTrace distinct path))⟩

theorem exactRun (distinct : keys.Nodup) (path : Path keys initial fs tip work s) :
    ∃ result, run empty (trace fs) = some result ∧
      balances result.accounts = s.accounts ∧ TotalWords.book result.totals = ⟨0,0,0⟩ := by
  have chain := programTrace distinct path
  obtain ⟨model,ok,_⟩ := (ValueFlow.fromGenesis distinct chain).2.2
  have eq := ValueFlow.readback distinct chain ok
  exact ⟨model,ok,eq.1,eq.2.trans (emptyPool path).1⟩

theorem exactBalances (distinct : keys.Nodup) (path : Path keys initial fs tip work s)
    (done : run empty (trace fs) = some m) :
    totalOf (balances m.accounts) keys + burned fs = issued .fast fs.length ∧
    ∀ q, q ∉ keys → balances m.accounts q = 0 := by
  have chain := programTrace distinct path
  constructor
  · rw [(ValueFlow.readback distinct chain done).1]
    exact supply distinct path
  · exact fun _ missing => ValueFlow.noOtherFunds distinct chain done missing

-- The state backend is supplied by the caller. The preservation condition
-- only equates individual account reads at the committed root to the result
-- of the independent word-level replay. It does not assume any balance sum.
abbrev Lookup := Nat → Holder → Option Nat

def preserved (lookup : Lookup) (f : Frame) (fs : List Frame) :=
  ∀ m, run empty (trace (fs ++ [f])) = some m →
    ∀ q, lookup f.step.store.root q = some (balances m.accounts q)

def reopened (get : Lookup) (f : Frame) : Wallets :=
  fun q => (get f.candidate.stateRoot.1 q).getD 0

theorem headerReads (distinct : keys.Nodup)
    (path : Path keys initial (fs ++ [f]) tip work s)
    {get : Lookup} (disk : preserved get f fs) :
    (∀ q, get f.candidate.stateRoot.1 q = some (s.accounts q)) ∧
    reopened get f = s.accounts := by
  obtain ⟨model,done,wallets,_⟩ := exactRun distinct path
  have root := (allReads path (f := f) (by simp)).2.2.2.1
  have same (q : Holder) : get f.candidate.stateRoot.1 q = some (s.accounts q) := by
    rw [← root,disk model done,wallets]
  exact ⟨same, funext fun q => by simp [reopened,same q]⟩

theorem readSupply (distinct : keys.Nodup)
    (path : Path keys initial (fs ++ [f]) tip work s)
    {get : Lookup} (disk : preserved get f fs) :
    totalOf (reopened get f) keys + burned (fs ++ [f]) = issued .fast (fs.length+1) ∧
    ∀ q, q ∉ keys → get f.candidate.stateRoot.1 q = some 0 := by
  have h := headerReads distinct path disk
  constructor
  · rw [h.2,supply distinct path,List.length_append,List.length_singleton]
  · obtain ⟨model,done,wallets,_⟩ := exactRun distinct path
    intro q outside
    rw [h.1,← wallets,(exactBalances distinct path done).2 q outside]

theorem accountEquation (distinct : keys.Nodup)
    (path : Path keys initial (fs ++ [f]) tip work s)
    {get : Lookup} (disk : preserved get f fs) (q : Holder) :
    reopened get f q + ValueFlow.count (ValueFlow.spent q) (trace (fs ++ [f])) =
      ValueFlow.count (ValueFlow.received q) (trace (fs ++ [f])) := by
  obtain ⟨model,done,wallets,_⟩ := exactRun distinct path
  rw [(headerReads distinct path disk).2,← wallets]
  exact ValueFlow.readAt distinct (programTrace distinct path) done q

#print axioms supply
#print axioms fits
#print axioms exactRun
#print axioms exactBalances
#print axioms headerReads
#print axioms readSupply
#print axioms accountEquation

end Ghost.BlockSettlement
