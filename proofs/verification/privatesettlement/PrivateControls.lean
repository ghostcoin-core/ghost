import PrivateAmounts
import PrivateEvidence

namespace Ghost.PrivateSettlement.Sample

def funded (nonce label amount : Nat) : Bool :=
  let job := Job.commit payer nonce label ⟨322744,100000000000,1000000000,765625000,amount⟩ ⟨32080,0⟩
  (execute keys (initial seed) [r1,{r2 with job := job}]).isSome

def adjust (r : Row) (f : Withdrawal → Withdrawal) : Row :=
  match r.job with
  | .reveal w => {r with job := .reveal (f w)}
  | _ => r

def enter (f : Withdrawal → Withdrawal) :=
  (execute keys (initial seed) (commonRows ++ [adjust r5 f])).isSome

def follow (f : Withdrawal → Withdrawal) :=
  (execute keys (initial seed) (commonRows ++ [r5,adjust r6 f])).isSome

def altered (f : Seen → Seen) :=
  view keys payer [] (initial seed) selected =
    some [s1,s2,s3,s4,s7,s8,s9,s10,s11,f s12]

instance (f : Seen → Seen) : Decidable (altered f) := by unfold altered; infer_instance

def oldTail := [r5,r6]

-- The kernel checks false alternatives, including an attempted replay with
-- the right amount and a different marker, and the converse.
example : funded 0 1 1000000000000000000 = true := by decide +kernel
example : enter id = true := by decide +kernel
example : follow id = true := by decide +kernel
example : altered id := by decide +kernel

-- Empty deposit.
example : ¬ (funded 0 1 0 = true) := by decide +kernel
-- Wrong nonce.
example : ¬ (funded 1 1 1000000000000000000 = true) := by decide +kernel
-- Excessive amount.
example : ¬ (funded 0 1 (2^96) = true) := by decide +kernel
-- Overdrawn payer.
example : ¬ (funded 0 1 7000000000000000000 = true) := by decide +kernel
-- Wrong parent price.
example : ¬ ((execute keys (initial seed) [{r1 with base := r1.base+1}]).isSome = true) := by decide +kernel
-- Unknown producer.
example : ¬ ((execute keys (initial seed) [{r1 with miner := 4}]).isSome = true) := by decide +kernel
-- Withdrawal before deposit.
example : ¬ ((execute keys (initial seed) [r5]).isSome = true) := by decide +kernel
-- Unissued input.
example : ¬ (enter (fun w => {w with input := 22}) = true) := by decide +kernel
-- Wrong coin value.
example : ¬ (enter (fun w => {w with input := 2}) = true) := by decide +kernel
-- Too much change.
example : ¬ (enter (fun w => {w with change := {w.change with amount := w.change.amount + 1}}) = true) := by decide +kernel
-- Already issued change label.
example : ¬ (enter (fun w => {w with change := {w.change with label := 2}}) = true) := by decide +kernel
-- Overpayment.
example : ¬ (enter (fun w => {w with out := w.out + 1}) = true) := by decide +kernel
-- Uncharged fee.
example : ¬ (enter (fun w => {w with fee := 0, out := w.out + w.fee}) = true) := by decide +kernel
-- Invalid fee window.
example : ¬ (enter (fun w => {w with reference := r2.base}) = true) := by decide +kernel
-- Unknown recipient.
example : ¬ (enter (fun w => {w with to := 4}) = true) := by decide +kernel
-- Used input with a fresh marker.
example : ¬ (follow (fun w => {w with input := 1, out := 1000000000000000000 - w.fee}) = true) := by decide +kernel
-- Fresh input with a used marker.
example : ¬ (follow (fun w => {w with marker := 1}) = true) := by decide +kernel
-- Wrong gas limit.
example : ¬ ((execute keys (initial seed) (commonRows ++ [{r5 with limit := 26614791}])).isSome = true) := by decide +kernel
-- Old row at the fork.
example : ¬ (view keys payer [] (initial seed) heavier = some [s1,s2,s3,s4,s5,s6,s9]) := by decide +kernel
-- Overwritten markers survive.
example : ¬ (s9.spent = s6.spent) := by decide +kernel
-- Replaced fees survive.
example : ¬ (burns selected = burns heavier + burns oldTail + burns [r10,r11,r12]) := by decide +kernel
-- Old index at the winning head.
example : ¬ (heads.getLast? = some [0,1,2,3,4,5,6,9,10,11,12]) := by decide +kernel
-- Incorrect burn and reward equality.
example : ¬ (s12.balances.sum = Emission.issued .fast 10) := by decide +kernel
-- Incorrect height.
example : ¬ (altered (fun x => {x with height := 9})) := by decide +kernel
-- Incorrect gas.
example : ¬ (altered (fun x => {x with gas := 26614791})) := by decide +kernel
-- Incorrect charged.
example : ¬ (altered (fun x => {x with charged := x.charged+1})) := by decide +kernel
-- Incorrect burn.
example : ¬ (altered (fun x => {x with burn := x.tip})) := by decide +kernel
-- Incorrect tip.
example : ¬ (altered (fun x => {x with tip := 0})) := by decide +kernel
-- Incorrect nonce.
example : ¬ (altered (fun x => {x with nonce := 3})) := by decide +kernel
-- Incorrect leaves.
example : ¬ (altered (fun x => {x with leaves := 4})) := by decide +kernel
-- Incorrect start.
example : ¬ (altered (fun x => {x with start := 5})) := by decide +kernel
-- Incorrect appends.
example : ¬ (altered (fun x => {x with appends := 0})) := by decide +kernel
-- Incorrect newMarkers.
example : ¬ (altered (fun x => {x with newMarkers := 0})) := by decide +kernel
-- Incorrect balances.
example : ¬ (altered (fun x => {x with balances := s11.balances})) := by decide +kernel
-- Incorrect incoming.
example : ¬ (altered (fun x => {x with incoming := 0})) := by decide +kernel
-- Incorrect outgoing.
example : ¬ (altered (fun x => {x with outgoing := s11.outgoing})) := by decide +kernel
-- Incorrect spent.
example : ¬ (altered (fun x => {x with spent := [1,2,4]})) := by decide +kernel
-- Incorrect entries.
example : ¬ (altered (fun x => {x with entries := [(1,2),(3,3),(4,3)]})) := by decide +kernel
-- Incorrect entries.
example : ¬ (altered (fun x => {x with entries := [(1,2),(4,4),(3,3)]})) := by decide +kernel

-- Account identities come from the members of the signed transaction and reveal rows.
example : ¬ (payer = recipient) := by decide +kernel
example : ¬ (altered (fun x => {x with balances := x.balances.reverse})) := by decide +kernel
example : ¬ (view keys recipient [] (initial seed) selected = some readings) := by decide +kernel
example : ¬ (view keys payer [] (initial seed) (commonRows ++ [adjust r5 (fun w => {w with to := replacement}),r6]) = some oldReadings) := by decide +kernel

end Ghost.PrivateSettlement.Sample
