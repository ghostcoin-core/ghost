import AccountNonce

namespace Ghost.AccountJournal

open Ghost.Opening (Wallets credit debit updated)
open Ghost.Supply (State Safe Steps accountWord)
open Ghost.GasFees (Offer Usage Halt prepay returnValue reward Eligible reserve settle
    prepaidWithRoom creditWords callState payment tentativeWord reserveSafe)

theorem sendCredits (w : Work) (payer to : Address) (n : Nat)
    (funded : n ≤ balances w payer) (fits : balances w payer < word)
    (room : debit (balances w) payer n to + n < word) :
    balances (nodeWrite (nodeWrite w (.sub payer n)) (.add to n)) =
      credit (debit (balances w) payer n) to n := by
  have taken := subWord w payer n funded fits
  rw [addWord _ _ _ (by rw [taken]; exact room),taken]

theorem callCredits (w : Work) (payer to : Address) (n : Nat)
    (funded : n ≤ balances w payer) (fits : balances w payer < word)
    (room : debit (balances w) payer n to + n < word) :
    balances (writes w (nodeCallOps w payer to n [])) =
      credit (debit (balances w) payer n) to n := by
  unfold nodeCallOps
  dsimp only
  split
  · split
    next zero =>
      subst n
      change balances w = _
      funext a
      by_cases src : a = payer <;> by_cases dest : a = to <;>
        simp_all [credit,debit,updated]
    next =>
      have carry : balances (nodeWrite w (.make to)) = balances w :=
        createBalance _ _
      rw [← carry] at funded fits room ⊢
      exact sendCredits _ _ _ _ funded fits room
  exact sendCredits _ _ _ _ funded fits room

theorem failedFrame (s : DB) (payer to : Address) (amount : Nat) (extra : List Op)
    (halt : Halt) (failed : halt ≠ .success)
    (fresh : ∀ rev ∈ s.live, rev.id < s.nextId) :
    let attempted := writes s.current (nodeCallOps s.current payer to amount extra)
    nodeCall s payer to amount extra halt =
      some ⟨⟨s.current.journal,attempted.extra⟩,s.live,s.nextId + 1⟩ := by
  simp only [nodeCall,if_pos failed]
  exact snapshotWrites s _ fresh

variable {xs : List Address} {s middle : State} {payer to beneficiary : Address}
  {o : Offer} {pool : Nat} {u : Usage}

theorem prepayLedger (w : Work) (matchStart : balances w = s.accounts)
    (safe : Safe xs s) (source : payer ∈ xs) (ok : Eligible o (s.accounts payer) pool) :
    balances (nodePrepaid w payer o) = (reserve s payer o).accounts := by
  have paid := (prepaidWithRoom ok).1
  have covered : prepay o ≤ balances w payer := by rw [matchStart]; omega
  have wordFits : balances w payer < word := by rw [matchStart]; exact accountWord safe source
  unfold nodePrepaid
  rw [(nonceBalance _ _ _).1, subWord _ _ _ covered wordFits, matchStart]
  rfl

theorem transferLedger (w : Work) (matchPaid : balances w = (reserve s payer o).accounts)
    (safe : Safe xs s) (source : payer ∈ xs) (dest : to ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) :
    balances (writes w (nodeCallOps w payer to o.value [])) =
      (payment (reserve s payer o) payer to o.value).accounts := by
  obtain ⟨paid,room⟩ := tentativeWord safe source dest ok
  have fits := accountWord (reserveSafe safe source ok).1 source
  rw [← matchPaid] at paid room fits
  rw [callCredits _ _ _ _ paid fits room, matchPaid]
  rfl

-- The stock argument supplies word bounds at both live additions,
-- including a refund followed by a tip to the same account.
theorem settlementLedger (w : Work) (matching : balances w = middle.accounts)
    (safe : Safe xs s) (source : payer ∈ xs) (miner : beneficiary ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) (left : u.left ≤ o.limit)
    (steps : Steps xs (reserve s payer o) middle) :
    balances (nodePay w payer beneficiary o u) = (settle middle payer beneficiary o u).accounts := by
  obtain ⟨room,tip,_⟩ := creditWords safe source miner ok left steps
  rw [← matching] at room tip
  have back := addWord w payer _ room
  unfold nodePay
  dsimp only
  rw [addWord _ _ _ (by rw [back]; exact tip),back,matching]
  rfl

theorem retainedSteps (safe : Safe xs s) (source : payer ∈ xs) (dest : to ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) (halt : Halt) :
    Steps xs (reserve s payer o) (callState s payer to o halt) := by
  unfold callState
  split
  · exact .more (.transfer source dest (tentativeWord safe source dest ok).1 rfl) (.done _)
  exact .done _

end Ghost.AccountJournal

#print axioms Ghost.AccountJournal.sendCredits
#print axioms Ghost.AccountJournal.callCredits
#print axioms Ghost.AccountJournal.failedFrame
#print axioms Ghost.AccountJournal.prepayLedger
#print axioms Ghost.AccountJournal.transferLedger
#print axioms Ghost.AccountJournal.settlementLedger
#print axioms Ghost.AccountJournal.retainedSteps
