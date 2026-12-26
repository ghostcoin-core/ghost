import FlowReceipt
import IntrinsicEntry

namespace Ghost.VMFlow

open Ghost.Intrinsic (Access measure payload extra byteCost tupleCost stage)
open Ghost.GasFees (Offer gate)

def prewarmed (address : Nat) (access : List Access) : List Nat :=
  access.flatMap fun a => if a.address = address then a.keys else []

def initialCost (p : Program) (access : List Access) (fee : Nat) :=
  21000 + (p.data.map byteCost).sum + (access.map tupleCost).sum + fee

def accountEntry (p : Program) (access : List Access) (fee : Nat)
    (o : Offer) (balance pool : Nat) :=
  stage .call (measure p.data access) fee o balance pool

theorem warmExact (address key : Nat) (access : List Access) :
    key ∈ prewarmed address access ↔ ∃ a ∈ access, a.address = address ∧ key ∈ a.keys := by
  simp only [prewarmed,List.mem_flatMap]
  apply exists_congr
  intro a
  by_cases same : a.address = address <;> simp [same]

variable {p : Program} {access : List Access} {scheme fee : Nat} {o : Offer}
  {before pool limit balance : Nat}

theorem accountReady (room : payload (measure p.data access) ≤ Intrinsic.accountLimit)
    (amount : extra .account scheme = some fee) (o : Offer) (balance pool : Nat) :
    (accountEntry p access fee o balance pool).verdict = .ready ↔ initialCost p access fee ≤ o.limit := by
  have sized := Intrinsic.envelope (Intrinsic.counts p.data access).1 room Intrinsic.schedule.2.2.2.1
  rw [accountEntry,Intrinsic.readyIff sized amount,Intrinsic.listPrice]
  simp [Intrinsic.fixed,Intrinsic.code,Intrinsic.surcharge,Intrinsic.Destination.commit,initialCost]

-- The declared limit is the only gas input. Entry supplies both the
-- computed intrinsic price and the gas available to the interpreter.
theorem accountRun (width : p.code.length+32 < 2^63) (profile : supported p)
    (room : payload (measure p.data access) ≤ Intrinsic.accountLimit)
    (amount : extra .account scheme = some fee) (admission : gate o balance pool = .ok)
    (value : o.value = p.value) (ready : initialCost p access fee ≤ o.limit)
    (block : before + pool = limit) (bounded : limit < 2^63) :
    let entry := accountEntry p access fee o balance pool
    let gas := entry.purchase.left
    entry.verdict = .ready ∧ gas + initialCost p access fee = o.limit ∧
     ∃ tr qs, run p (gas+1) (start p gas) = some tr ∧ Result p gas (start p gas) tr ∧
       Settled p o gas (initialCost p access fee) before pool balance limit tr qs ∧
       (∀ other, Executes p (start p gas) other → other = tr) := by
  have ok := GasFees.accepted.mp admission
  have entry := (accountReady room amount o balance pool).mpr ready
  have sized := Intrinsic.envelope (Intrinsic.counts p.data access).1 room Intrinsic.schedule.2.2.2.1
  have gas := (Intrinsic.entryExact sized amount ok (d := .call) entry).2.1
  rw [Intrinsic.listPrice] at gas
  simp only [Intrinsic.fixed,Intrinsic.code,Intrinsic.surcharge,Intrinsic.Destination.commit,
    Nat.add_zero,show (Intrinsic.Destination.call == .coin) = false by rfl,
    show (Intrinsic.Destination.call == .data) = false by rfl,Bool.or_self,Bool.false_eq_true,
    show Intrinsic.Destination.call ≠ .create by decide,↓reduceIte] at gas
  have exact : (accountEntry p access fee o balance pool).purchase.left + initialCost p access fee =
      o.limit := gas
  have limitGas := ok.gasRoom
  exact ⟨entry,exact,publicRun width profile (by omega) ok value
    ((Nat.add_comm _ _).trans exact) block (by omega)⟩

end Ghost.VMFlow

#print axioms Ghost.VMFlow.warmExact
#print axioms Ghost.VMFlow.accountReady
#print axioms Ghost.VMFlow.accountRun
