import Moves
import MachineReward

namespace Ghost.Supply

open Ghost.Opening (Wallets Holder totalOf sumCredit credit sumDebit amountWithin)
open Ghost.Emission

def payMiner (s : State) (to : Holder) (n : Nat) : State :=
  {s with accounts := credit s.accounts to n}

def genesis (accounts : Wallets) : State := ⟨accounts, ⟨0,0,0⟩, [], 0⟩

/-- Heights count blocks after genesis. One subsidy is posted after the
selected transaction effects. An orphaned suffix is omitted altogether. -/
inductive Branch (p : Profile) (xs : List Holder) (start : Wallets) : Nat → State → Prop
  | origin : Branch p xs start 0 (genesis start)
  | append {n s t miner} (prior : Branch p xs start n s)
      (width : n + 1 < 2^64) (txs : Steps xs s t) (inside : miner ∈ xs) :
    Branch p xs start (n+1) (payMiner t miner (implementation p (n+1)))

variable {p : Profile} {xs : List Holder} {start : Wallets} {n : Nat} {s t : State}

theorem heightBound (path : Branch p xs start n s) : n < 2^64 := by
  cases path with
  | origin => decide
  | append _ width _ _ => exact width

theorem creditOnce (h : xs.Nodup) {a : Holder} (miner : a ∈ xs) (s : State) (v : Nat) :
    stock xs (payMiner s a v) = stock xs s + v := by
  simp only [stock, payMiner, sumCredit h miner]
  omega

theorem noOverflow (cap : totalOf start xs < 2^255) (path : Branch p xs start n s) :
    totalOf start xs + issued p n < 2^256 := by
  have := issuanceWidth p (heightBound path)
  omega

theorem completeSupply (keys : xs.Nodup) (cap : totalOf start xs < 2^255)
    (path : Branch p xs start n s) :
    Safe xs s ∧ stock xs s = totalOf start xs + issued p n := by
  induction path with
  | origin =>
    have h : totalOf start xs < 2^256 := by omega
    exact ⟨fromNothing xs start keys h, rfl⟩
  | @append n s t miner prior width steps inside ih =>
    have a := sequenceCovered ih.1 steps
    have eq := creditOnce keys inside t (implementation p (n+1))
    rw [a.equal, ih.2, wordAgreement, Nat.add_assoc, ← issuanceStep] at eq
    have bound := noOverflow cap (Branch.append prior width steps inside)
    refine ⟨⟨keys, a.backed, ?_⟩, ?_⟩ <;> rw [wordAgreement] <;> omega

end Ghost.Supply

#print axioms Ghost.Supply.heightBound
#print axioms Ghost.Supply.creditOnce
#print axioms Ghost.Supply.noOverflow
#print axioms Ghost.Supply.completeSupply
