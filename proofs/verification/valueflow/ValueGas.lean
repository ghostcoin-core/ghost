import ValueMoves

namespace Ghost.ValueFlow

open Ghost.Opening (Holder)
open Ghost.GasFees (Offer Usage Halt Eligible prepay returnValue reward reserve settle
  prepaidWithRoom creditWords reserveSafe callState applied)
open Ghost.Supply (State Safe Unchanged accountWord)

-- Account for the temporary reduction of stock while gas is prepaid.
-- The middle program can include private postings, with or without
-- public transfers. The debit and refund surround the retained middle.
def purchase (payer : Holder) (o : Offer) : List Op := [.sub payer (prepay o)]

def refund (payer beneficiary : Holder) (o : Offer) (u : Usage) : List Op :=
  [.add payer (returnValue o u),.add beneficiary (reward o u)]

def metered (payer beneficiary : Holder) (o : Offer) (u : Usage) (ps : List Op) :=
  purchase payer o ++ (ps ++ refund payer beneficiary o u)

variable {xs : List Holder} {s t : State} {payer to miner : Holder}
    {o : Offer} {u : Usage} {pool : Nat} {ps : List Op}

theorem buyPost (start : Safe xs s) (src : payer ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) :
    inspect (view s) (purchase payer o) = some (view (reserve s payer o)) := by
  have paid := (prepaidWithRoom ok).1
  exact minus _ (Nat.le_of_add_right_le paid) (accountWord start src)

theorem refundPost (start : Safe xs s) (src : payer ∈ xs) (dest : miner ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) (valid : u.left ≤ o.limit)
    (inner : Program xs (reserve s payer o) ps t) :
    inspect (view t) (refund payer miner o u) = some (view (settle t payer miner o u)) := by
  obtain ⟨a,b,_⟩ := creditWords start src dest ok valid (allAdmitted inner)
  exact sequence (plus _ a) (plus _ b)

theorem feeFrame (start : Safe xs s) (src : payer ∈ xs) (dest : miner ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) (valid : u.left ≤ o.limit)
    (inner : Program xs (reserve s payer o) ps t) :
    inspect (view s) (metered payer miner o u ps) = some (view (settle t payer miner o u)) ∧
    Unchanged xs s (settle t payer miner o u) := by
  have first := buyPost start src ok
  have middle := program (reserveSafe start src ok).1 inner
  have last := refundPost start src dest ok valid inner
  exact ⟨sequence first (sequence middle last),
    GasFees.retained start src dest ok valid (allAdmitted inner)⟩

def call (payer to : Holder) (o : Offer) (halt : Halt) :=
  if halt = .success then send payer to o.value o.value else []

theorem plainCall (start : Safe xs s) (src : payer ∈ xs) (dest : to ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) (halt : Halt) :
    Program xs (reserve s payer o) (call payer to o halt) (callState s payer to o halt) := by
  unfold call callState
  dsimp only
  split
  · exact .more (.transfer src dest (GasFees.tentativeWord start src dest ok).1 rfl) (.done _)
  · exact .done _

theorem plain (start : Safe xs s) (src : payer ∈ xs) (dest : to ∈ xs) (inside : miner ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) (valid : u.left ≤ o.limit) (halt : Halt) :
    inspect (view s) (metered payer miner o u (call payer to o halt)) =
      some (view (applied s payer to miner o u halt)) :=
  (feeFrame start src inside ok valid (plainCall start src dest ok halt)).1

theorem noRetainedCall (payer to miner : Holder) (o : Offer) (u : Usage)
    {halt : Halt} (failed : halt ≠ .success) :
    metered payer miner o u (call payer to o halt) =
    purchase payer o ++ refund payer miner o u := by
  simp [metered,call,failed]

#print axioms buyPost
#print axioms refundPost
#print axioms feeFrame
#print axioms plainCall
#print axioms plain
#print axioms noRetainedCall

end Ghost.ValueFlow
