import ValueEquation
import ValueBlock

namespace Ghost.ValueFlow

open Ghost.Opening (Holder Wallets totalOf)
open Ghost.Supply (State Safe stock payMiner genesis testBalances)
open Ghost.Emission (Profile implementation issued)

-- A block may contain both gas-prepaid executions and single retained
-- postings. Height is checked once, before issuing one final reward.
inductive Chain (p : Profile) (xs : List Holder) (start : Wallets) :
    Nat → List Op → State → Prop
  | origin : Chain p xs start 0 [] (genesis start)
  | append {n s t ps qs miner} (prior : Chain p xs start n ps s)
      (width : n + 1 < 2^64) (block : Block xs s qs t) (inside : miner ∈ xs) :
    Chain p xs start (n+1) (ps ++ finish p (n+1) miner qs)
      (payMiner t miner (implementation p (n+1)))

variable {xs : List Holder} {s t : State} {ps qs : List Op}
    {p : Profile} {n : Nat} {start : Wallets}

theorem extendTrace (path : Trace p xs start n ps s) : Chain p xs start n ps s := by
  induction path with
  | origin => exact .origin
  | append _ width txs inside ih => exact .append ih width (.unmetered txs) inside

theorem allPrograms (path : Supply.Branch p xs start n s) : ∃ ps, Chain p xs start n ps s := by
  obtain ⟨_,h⟩ := code path
  exact ⟨_,extendTrace h⟩

theorem chainHeight (h : Chain p xs start n ps s) : n < 2^64 := by
  cases h with
  | origin => decide
  | append _ width _ _ => exact width

theorem nextAmount (p : Profile) (n : Nat) (start : Wallets) (xs : List Holder) :
    totalOf start xs + issued p n + implementation p (n+1) =
      totalOf start xs + issued p (n+1) := by
  rw [Emission.wordAgreement,Emission.issuanceStep,Nat.add_assoc]

theorem invariant (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (path : Chain p xs start n ps s) :
    Safe xs s ∧ stock xs s = totalOf start xs + issued p n ∧
      inspect (view (genesis start)) ps = some (view s) := by
  induction path with
  | origin =>
    have bound : totalOf start xs < 2^256 := by omega
    exact ⟨Supply.fromNothing xs start keys bound,rfl,rfl⟩
  | @append n s t ps qs miner _ width block inside ih =>
    obtain ⟨safe,eq,ok⟩ := ih
    have amount : stock xs s + implementation p (n+1) = totalOf start xs + issued p (n+1) := by
      rw [eq,nextAmount]
    have capNext : stock xs s + implementation p (n+1) < 2^256 := by
      have := Emission.issuanceWidth p width
      omega
    obtain ⟨valid,next⟩ := rewardSafe safe block inside capNext
    exact ⟨valid,next.trans amount,sequence ok (mixedPost safe block inside capNext)⟩

theorem fromGenesis (keys : xs.Nodup) (path : Chain .fast xs testBalances n ps s) :
    Safe xs s ∧ stock xs s = issued .fast n ∧
      ∃ m, run empty ps = some m ∧ observe m = view s := by
  obtain ⟨valid,eq,ok⟩ := invariant keys (testLimit xs) path
  rw [Supply.noInitialStock,Nat.zero_add] at eq
  exact ⟨valid,eq,exactRun emptyMatches ok⟩

theorem beforeFinish (keys : xs.Nodup) (path : Chain .fast xs testBalances n (ps ++ qs) s) :
    ∃ a b c, run empty ps = some a ∧ run a qs = some b ∧
      inspect (view (genesis testBalances)) ps = some c ∧ observe a = c ∧
      inspect c qs = some (view s) ∧ observe b = view s :=
  exactPrefix emptyMatches (invariant keys (testLimit xs) path).2.2

#print axioms extendTrace
#print axioms allPrograms
#print axioms chainHeight
#print axioms nextAmount
#print axioms invariant
#print axioms fromGenesis
#print axioms beforeFinish

end Ghost.ValueFlow
