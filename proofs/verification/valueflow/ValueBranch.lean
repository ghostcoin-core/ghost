import ValueMoves

namespace Ghost.ValueFlow

open Ghost.Opening (Holder Wallets totalOf)
open Ghost.Emission (Profile implementation issued)
open Ghost.Supply

def finish (p : Profile) (height : Nat) (miner : Holder) (ps : List Op) : List Op :=
  ps ++ [.add miner (implementation p height)]

inductive Trace (p : Profile) (xs : List Holder) (start : Wallets) :
    Nat → List Op → State → Prop
  | origin : Trace p xs start 0 [] (genesis start)
  | append {n s t ps qs miner} (prior : Trace p xs start n ps s)
      (width : n + 1 < 2^64) (block : Program xs s qs t) (inside : miner ∈ xs) :
    Trace p xs start (n+1) (ps ++ finish p (n+1) miner qs)
      (payMiner t miner (implementation p (n+1)))

variable {p : Profile} {xs : List Holder} {start : Wallets} {n : Nat}
    {s t : State} {ps qs : List Op} {m m' : Machine}

theorem branch (path : Trace p xs start n ps s) : Branch p xs start n s := by
  induction path with
  | origin => exact .origin
  | append _ width block inside ih => exact .append ih width (allAdmitted block) inside

theorem code (path : Branch p xs start n s) : ∃ ps, Trace p xs start n ps s := by
  induction path with
  | origin => exact ⟨_,.origin⟩
  | append _ width steps inside ih =>
    obtain ⟨_,prefixPath⟩ := ih
    obtain ⟨_,p⟩ := lowerAll steps
    exact ⟨_,.append prefixPath width p inside⟩

theorem modeledIff : Branch p xs start n s ↔ ∃ ps, Trace p xs start n ps s :=
  ⟨code, fun ⟨_,h⟩ => branch h⟩

theorem blockExecution (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (prior : Branch p xs start n s) (width : n+1 < 2^64)
    (txs : Program xs s qs t) {miner : Holder} (inside : miner ∈ xs) :
    inspect (view s) (finish p (n+1) miner qs) =
      some (view (payMiner t miner (implementation p (n+1)))) := by
  have safe := (completeSupply keys cap prior).1
  have finalState := Branch.append prior width (allAdmitted txs) inside
  have fit := accountWord (completeSupply keys cap finalState).1 inside
  have limit : t.accounts miner + implementation p (n+1) < 2^256 := by
    simp [payMiner,Opening.credit,Opening.updated] at fit
    exact fit
  exact sequence (program safe txs) (plus _ limit)

theorem traceExecution (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (path : Trace p xs start n ps s) :
    inspect (view (genesis start)) ps = some (view s) := by
  induction path with
  | origin => rfl
  | append prior width txs inside ih =>
    exact sequence ih (blockExecution keys cap (branch prior) width txs inside)

theorem branchRun (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (initial : observe m = view (genesis start)) (path : Trace p xs start n ps s) :
    ∃ k, run m ps = some k ∧ observe k = view s :=
  exactRun initial (traceExecution keys cap path)

theorem prefixRun (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (initial : observe m = view (genesis start)) (path : Trace p xs start n (ps ++ qs) s) :
    ∃ k v, run m ps = some k ∧ inspect (view (genesis start)) ps = some v ∧ observe k = v := by
  obtain ⟨k,_,v,r,_,h,e,_⟩ := exactPrefix initial (traceExecution keys cap path)
  exact ⟨k,v,r,h,e⟩

theorem branchLedger (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (initial : observe m = view (genesis start)) (path : Trace p xs start n ps s)
    (done : run m ps = some m') :
    AccountJournal.balances m'.accounts = s.accounts ∧ TotalWords.book m'.totals = s.pool := by
  have eq := uniqueView initial (traceExecution keys cap path) done
  change (observe m').balances = (view s).balances ∧ (observe m').pool = (view s).pool
  rw [eq]
  exact ⟨rfl,rfl⟩

#print axioms branch
#print axioms code
#print axioms modeledIff
#print axioms blockExecution
#print axioms traceExecution
#print axioms branchRun
#print axioms prefixRun
#print axioms branchLedger

end Ghost.ValueFlow
