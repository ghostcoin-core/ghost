import ValueBalances

namespace Ghost.ValueFlow

open Ghost.Opening (Holder totalOf)
open Ghost.Supply (State testBalances genesis noInitialStock)
open Ghost.AccountJournal (balances)

variable {xs ys : List Holder} {s : State} {n : Nat} {ps : List Op} {m : Machine}

theorem outsideCounts (scope : covered xs ps) {q : Holder} (out : q ∉ xs) :
    count (spent q) ps = 0 ∧ count (received q) ps = 0 := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    have head := scope p List.mem_cons_self
    obtain ⟨l,r⟩ := ih (fun x hx => scope x (List.mem_cons_of_mem p hx))
    simp only [count,List.map_cons,List.sum_cons] at l r ⊢
    rw [l,r]
    cases p with
    | add a v | sub a v =>
      have ne : q ≠ a := by intro eq; subst a; exact out head
      simp [spent,received,ne]
    | post => exact ⟨rfl,rfl⟩

theorem readAt (keys : xs.Nodup) (path : Chain .fast xs testBalances n ps s)
    (done : run empty ps = some m) (q : Holder) :
    balances m.accounts q + count (spent q) ps = count (received q) ps := by
  have h := everyAccount (invariant keys (testLimit xs) path).2.2 q
  rw [(readback keys path done).1]
  change s.accounts q + _ = testBalances q + _ at h
  rwa [Supply.noInitialAccount,Nat.zero_add] at h

theorem noOtherFunds (keys : xs.Nodup) (path : Chain .fast xs testBalances n ps s)
    (done : run empty ps = some m) {q : Holder} (outside : q ∉ xs) :
    balances m.accounts q = 0 := by
  obtain ⟨l,r⟩ := outsideCounts (chainCovered path) outside
  have h := readAt keys path done q
  rwa [l,r,Nat.add_zero] at h

theorem accountsComplete (keys : xs.Nodup) (path : Chain .fast xs testBalances n ps s)
    (done : run empty ps = some m) {q : Holder} (positive : 0 < balances m.accounts q) :
    q ∈ xs := by
  by_cases h : q ∈ xs
  · exact h
  have eq := noOtherFunds keys path done h
  omega

theorem netIncome (keys : xs.Nodup) (path : Chain .fast xs testBalances n ps s)
    (done : run empty ps = some m) (uniq : ys.Nodup) (scope : covered ys ps) :
    totalOf (balances m.accounts) ys + count expense ps = count income ps := by
  have h := everyTotal uniq scope (invariant keys (testLimit xs) path).2.2
  rw [(readback keys path done).1]
  change totalOf s.accounts ys + _ = totalOf testBalances ys + _ at h
  rwa [noInitialStock,Nat.zero_add] at h

theorem anyCover (keys : xs.Nodup) (path : Chain .fast xs testBalances n ps s)
    (done : run empty ps = some m) (uniq : ys.Nodup) (scope : covered ys ps) :
    totalOf (balances m.accounts) ys = totalOf (balances m.accounts) xs := by
  have a := netIncome keys path done keys (chainCovered path)
  have b := netIncome keys path done uniq scope
  omega

theorem coverageIndependent (keys : xs.Nodup) (path : Chain .fast xs testBalances n ps s)
    (done : run empty ps = some m) (uniq : ys.Nodup) (scope : covered ys ps) :
    (stockRead ys m).map (· + s.retired) = some (Emission.issued .fast n) := by
  have h := exactSupply keys path done
  unfold stockRead at h ⊢
  rwa [anyCover keys path done uniq scope]

#print axioms outsideCounts
#print axioms readAt
#print axioms noOtherFunds
#print axioms accountsComplete
#print axioms netIncome
#print axioms anyCover
#print axioms coverageIndependent

end Ghost.ValueFlow
