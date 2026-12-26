import ValueChain

namespace Ghost.ValueFlow

open Ghost.Opening (Holder totalOf)
open Ghost.Supply (State Safe stock circulating testBalances)
open Ghost.Emission (issued)
open Ghost.AccountJournal (balances)
open Ghost.TotalWords (book held value)

variable {xs : List Holder} {s t : State} {ps qs : List Op} {n : Nat} {m k : Machine}

theorem readback (keys : xs.Nodup) (path : Chain .fast xs testBalances n ps s)
    (done : run empty ps = some m) :
    balances m.accounts = s.accounts ∧ book m.totals = s.pool := by
  have eq := uniqueView emptyMatches (invariant keys (testLimit xs) path).2.2 done
  change (observe m).balances = (view s).balances ∧ (observe m).pool = (view s).pool
  rw [eq]
  exact ⟨rfl,rfl⟩

theorem hiddenWords (keys : xs.Nodup) (path : Chain .fast xs testBalances n ps s)
    (done : run empty ps = some m) :
    ∃ v, TotalWords.hidden m.totals = some v ∧
      value v + (book m.totals).outgoing = (book m.totals).incoming ∧
      value (held m.totals) = Escrow.reserve s.slots := by
  have pool := (readback keys path done).2
  have safe := (fromGenesis keys path).1.backed
  have cover : (book m.totals).outgoing ≤ (book m.totals).incoming := by
    rw [pool]
    exact safe.covered
  obtain ⟨v,r,e⟩ := TotalWords.hiddenCovered m.totals cover
  refine ⟨v,r,e,?_⟩
  rw [(TotalWords.totalsExact _).2.2,pool,safe.exactReserve]

theorem readStock (keys : xs.Nodup) (path : Chain .fast xs testBalances n ps s)
    (done : run empty ps = some m) : stockRead xs m = some (circulating xs s) := by
  obtain ⟨accounts,pool⟩ := readback keys path done
  have safe := (fromGenesis keys path).1.backed
  have ok : (book m.totals).outgoing ≤ (book m.totals).incoming := by
    rw [pool]
    exact safe.covered
  rw [visible _ _ ok,accounts,pool,safe.exactReserve]
  rfl

theorem exactSupply (keys : xs.Nodup) (path : Chain .fast xs testBalances n ps s)
    (done : run empty ps = some m) :
    (stockRead xs m).map (· + s.retired) = some (issued .fast n) := by
  obtain ⟨safe,amount,_⟩ := fromGenesis keys path
  rw [readStock keys path done,Option.map_some]
  exact congrArg some ((Supply.spendable safe).trans amount)

theorem totalSupply (keys : xs.Nodup) (path : Chain .fast xs testBalances n ps s) :
    ∃ m v, run empty ps = some m ∧ TotalWords.hidden m.totals = some v ∧
      value (held m.totals) = Escrow.reserve s.slots ∧
      totalOf (balances m.accounts) xs + value v + value (held m.totals) + s.retired =
        issued .fast n ∧ issued .fast n < 2^128 := by
  obtain ⟨m,done,_⟩ := (fromGenesis keys path).2.2
  obtain ⟨v,r,_,eq⟩ := hiddenWords keys path done
  have supply := exactSupply keys path done
  rw [stockRead,r,Option.map_some,Option.map_some] at supply
  exact ⟨m,v,done,r,eq,Option.some.inj supply,Emission.issuanceWidth _ (chainHeight path)⟩

theorem sameIssuance (keys : xs.Nodup)
    (left : Chain .fast xs testBalances n ps s) (right : Chain .fast xs testBalances n qs t)
    (first : run empty ps = some m) (second : run empty qs = some k) :
    (stockRead xs m).map (· + s.retired) = (stockRead xs k).map (· + t.retired) :=
  (exactSupply keys left first).trans (exactSupply keys right second).symm

theorem branchDifference (keys : xs.Nodup)
    (left : Chain .fast xs testBalances n ps s) (right : Chain .fast xs testBalances n qs t)
    (first : run empty ps = some m) (second : run empty qs = some k)
    {a b : Nat} (readA : stockRead xs m = some a) (readB : stockRead xs k = some b) :
    a ≤ b ↔ t.retired ≤ s.retired := by
  have h := sameIssuance keys left right first second
  simp only [readA,readB,Option.map_some, Option.some.injEq] at h
  omega

#print axioms readback
#print axioms hiddenWords
#print axioms readStock
#print axioms exactSupply
#print axioms totalSupply
#print axioms sameIssuance
#print axioms branchDifference

end Ghost.ValueFlow
