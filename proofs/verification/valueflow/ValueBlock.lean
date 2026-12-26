import ValueRoutes
import ValueBranch
import ValueCall

namespace Ghost.ValueFlow

open Ghost.Opening (Holder)
open Ghost.GasFees (Offer Usage Eligible reserve settle)
open Ghost.Supply (State Safe Unchanged accountWord stock payMiner creditOnce)
open Ghost.Emission (Profile implementation)

-- An admitted coin payout releases the combined amount once. Its
-- accounting state factors into two credits, including when the
-- beneficiary and the producer are the same address.
def payout (s : State) (to miner : Holder) (out fee tip burn : Nat) :=
  Supply.hiddenFee (Supply.hiddenFee s to out out 0) miner fee tip burn

theorem twoCredits {xs : List Holder} {s : State} {to miner : Holder}
    {out fee tip burn : Nat} (start : Safe xs s) (recipient : to ∈ xs)
    (producer : miner ∈ xs) (cover : s.pool.outgoing + (out + fee) ≤ s.pool.incoming)
    (split : fee = tip + burn) :
    inspect (view s) (nodeCoinOut to miner out fee tip) =
      some (view (payout s to miner out fee tip burn)) ∧
    Unchanged xs s (payout s to miner out fee tip burn) := by
  have first := Supply.policyCharge start recipient
    (show s.pool.outgoing + out ≤ s.pool.incoming by omega) (show out = out + 0 from rfl)
  have mid := first.safe start
  have haveFee : (Supply.hiddenFee s to out out 0).pool.outgoing + fee ≤
      (Supply.hiddenFee s to out out 0).pool.incoming := by
    simpa only [Supply.hiddenFee,Nat.add_assoc] using cover
  have last := Supply.policyCharge mid producer haveFee split
  refine ⟨?_,first.trans last⟩
  have fit := plusLimit (accountWord mid recipient)
  have room := plusLimit (accountWord (last.safe mid) producer)
  have bound := Nat.lt_of_le_of_lt cover start.backed.fits.1
  simp only [payout,Supply.hiddenFee,view,Nat.add_assoc]
  exact sequence (outgoing _ bound) (sequence (plus _ fit) (plus _ room))

-- Allow any mix of plain retained movements and gas-prepaid frames.
-- In each frame the value operations run against the reduced balance.
inductive Block (xs : List Holder) : State → List Op → State → Prop
  | unmetered {s t ps} (p : Program xs s ps t) : Block xs s ps t
  | release {s : State} {to miner out fee tip burn}
      (recipient : to ∈ xs) (producer : miner ∈ xs)
      (cover : s.pool.outgoing + (out + fee) ≤ s.pool.incoming) (split : fee = tip + burn) :
    Block xs s (nodeCoinOut to miner out fee tip) (payout s to miner out fee tip burn)
  | paid {s t ps payer miner pool} {o : Offer} {u : Usage}
      (source : payer ∈ xs) (dest : miner ∈ xs)
      (ok : Eligible o (s.accounts payer) pool) (valid : u.left ≤ o.limit)
      (inner : Program xs (reserve s payer o) ps t) :
    Block xs s (metered payer miner o u ps) (settle t payer miner o u)
  | join {s t u ps qs} (l : Block xs s ps t) (r : Block xs t qs u) :
    Block xs s (ps ++ qs) u

variable {xs : List Holder} {s t : State} {ps : List Op}
    {payer miner : Holder} {p : Profile} {h : Nat}

theorem retainedBlock (start : Safe xs s) (block : Block xs s ps t) :
    inspect (view s) ps = some (view t) ∧ Unchanged xs s t := by
  induction block with
  | unmetered p => exact ⟨program start p,Supply.sequenceCovered start (allAdmitted p)⟩
  | release recipient producer cover split => exact twoCredits start recipient producer cover split
  | paid src dest ok valid inner => exact feeFrame start src dest ok valid inner
  | join _ _ ih jh =>
    obtain ⟨left,earlier⟩ := ih start
    obtain ⟨right,later⟩ := jh (earlier.safe start)
    exact ⟨sequence left right,earlier.trans later⟩

theorem publicBlock (start : Safe xs s) (src : payer ∈ xs) {to : Holder} (dest : to ∈ xs)
    (inside : miner ∈ xs) {pool : Nat} {o : Offer} {u : Usage}
    (ok : Eligible o (s.accounts payer) pool) (valid : u.left ≤ o.limit) (halt : GasFees.Halt) :
    Block xs s (metered payer miner o u (call payer to o halt))
      (GasFees.applied s payer to miner o u halt) :=
  .paid src inside ok valid (plainCall start src dest ok halt)

theorem preserveBlock (start : Safe xs s) (block : Block xs s ps t) :
    Safe xs t ∧ stock xs t = stock xs s ∧ s.retired ≤ t.retired := by
  have kept := (retainedBlock start block).2
  exact ⟨kept.safe start,kept.equal,kept.retired⟩

theorem rewardSafe (start : Safe xs s) (block : Block xs s ps t) (inside : miner ∈ xs)
    (fit : stock xs s + implementation p h < 2^256) :
    let last := payMiner t miner (implementation p h)
    Safe xs last ∧ stock xs last = stock xs s + implementation p h := by
  obtain ⟨ok,same,_⟩ := preserveBlock start block
  have eq := creditOnce start.distinct inside t (implementation p h)
  rw [same] at eq
  refine ⟨⟨ok.distinct,ok.backed,?_⟩,eq⟩
  rw [eq]
  exact fit

theorem mixedPost (start : Safe xs s) (block : Block xs s ps t) (inside : miner ∈ xs)
    (fit : stock xs s + implementation p h < 2^256) :
    inspect (view s) (finish p h miner ps) =
      some (view (payMiner t miner (implementation p h))) := by
  have ready := (rewardSafe start block inside fit).1
  have amount := accountWord ready inside
  have room : t.accounts miner + implementation p h < 2^256 := by
    simpa [payMiner,Opening.credit,Opening.updated] using amount
  exact sequence (retainedBlock start block).1 (plus _ room)

#print axioms twoCredits
#print axioms retainedBlock
#print axioms publicBlock
#print axioms preserveBlock
#print axioms rewardSafe
#print axioms mixedPost

end Ghost.ValueFlow
