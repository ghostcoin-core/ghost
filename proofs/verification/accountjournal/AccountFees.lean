import AccountPayment

namespace Ghost.AccountJournal

open Ghost.Supply (State Safe)
open Ghost.GasFees (Offer Usage Halt Eligible applied kept reserve settle callState
  net reward balanceAt burned failedSelf charged refund noCounter exhausted)

variable {xs : List Address} {s : State} {payer to beneficiary : Address}
  {o : Offer} {pool : Nat}

theorem callApplied (db : DB) (fresh : ∀ rev ∈ db.live, rev.id < db.nextId)
    (matching : balances db.current = s.accounts)
    (safe : Safe xs s) (source : payer ∈ xs) (dest : to ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) (halt : Halt) (extra : List Op)
    (plain : halt = .success → extra = []) :
    let paid := {db with current := nodePrepaid db.current payer o}
    ∃ after, nodeCall paid payer to o.value extra halt = some after ∧
      balances after.current = (callState s payer to o halt).accounts := by
  have debit := prepayLedger _ matching safe source ok
  let paid := {db with current := nodePrepaid db.current payer o}
  by_cases success : halt = .success
  · obtain rfl := plain success
    refine ⟨execute (nodeSnapshot paid).2 (nodeCallOps paid.current payer to o.value []),
      by simp [paid,nodeCall,success], ?_⟩
    rw [callState, if_pos success]
    exact transferLedger _ debit safe source dest ok
  · refine ⟨_,failedFrame paid payer to o.value extra halt success fresh,?_⟩
    rw [callState,if_neg success]
    exact debit

-- The failure cases permit arbitrary tentative balance, account and
-- refund edits. The success case retains the top-level transfer alone.
theorem transactionAccounts (db : DB) (fresh : ∀ rev ∈ db.live, rev.id < db.nextId)
    (matching : balances db.current = s.accounts)
    (safe : Safe xs s) (source : payer ∈ xs) (dest : to ∈ xs) (miner : beneficiary ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) (halt : Halt) (extra : List Op)
    (plain : halt = .success → extra = []) (left : Nat) (remaining : left ≤ o.limit) :
    ∃ after u, nodeTransaction db payer to beneficiary o extra halt left = some (after,u) ∧
      u.left ≤ o.limit ∧ balances after.current = (applied s payer to beneficiary o u halt).accounts ∧
      ∀ a, balances after.current a + (if a = payer then kept o halt + net o u else 0) =
        balances db.current a + (if a = to then kept o halt else 0) +
          (if a = beneficiary then reward o u else 0) := by
  obtain ⟨done,result,equiv⟩ := callApplied db fresh matching safe source dest ok halt extra plain
  let u := nodeUsage done.current halt left
  have fits : u.left ≤ o.limit := by
    simp only [u,nodeUsage]
    split <;> omega
  have settled := settlementLedger done.current equiv safe source miner ok fits
    (retainedSteps safe source dest ok halt)
  refine ⟨{done with current := nodePay done.current payer beneficiary o u}, u,
    by simp [nodeTransaction,result,u], fits, settled, ?_⟩
  intro a
  dsimp only
  rw [settled,matching]
  exact balanceAt ok fits to beneficiary halt a

-- The VM snapshot is taken after purchase and nonce increment. A failed
-- ordinary call consumes only that revision and its own temporary writes.
theorem failureState (db : DB) (fresh : ∀ rev ∈ db.live, rev.id < db.nextId)
    (clean : db.current.journal.values.refund = 0)
    (payer to beneficiary : Address) (o : Offer) (extra : List Op) (halt : Halt)
    (failed : halt ≠ .success) (left : Nat) :
    let used := if halt = .exceptional then 0 else left
    let u : Usage := ⟨used,0⟩
    ∃ after, nodeTransaction db payer to beneficiary o extra halt left = some (after,u) ∧
      after.live = db.live ∧ after.nextId = db.nextId + 1 ∧
      nonceAt after.current payer = (nonceAt db.current payer + 1) % gasWord ∧
      after.current.journal.values.refund = 0 ∧ refund o u = 0 ∧ charged o u = o.limit - used := by
  let paid := {db with current := nodePrepaid db.current payer o}
  let used := if halt = .exceptional then 0 else left
  let u : Usage := ⟨used,0⟩
  obtain ⟨nonce,counter⟩ := paidCounter db.current payer o
  have zero := counter.trans clean
  let attempted := writes paid.current (nodeCallOps paid.current payer to o.value extra)
  let restored : DB := ⟨⟨paid.current.journal,attempted.extra⟩,paid.live,paid.nextId+1⟩
  have call : nodeCall paid payer to o.value extra halt = some restored :=
    failedFrame _ _ _ _ _ _ failed fresh
  have usage : nodeUsage restored.current halt left = u := by
    change Usage.mk used (nodePrepaid db.current payer o).journal.values.refund = u
    rw [zero]
  have infoEq := payInfo restored.current payer beneficiary o u
  refine ⟨{restored with current := nodePay restored.current payer beneficiary o u},
    ?_,rfl,rfl,?_,?_,(noCounter o used).1,(noCounter o used).2.1⟩
  · simp only [nodeTransaction, show {db with current := nodePrepaid db.current payer o} = paid from rfl,
      call]
    exact congrArg (fun z => some ({restored with current := nodePay restored.current payer beneficiary o z},z)) usage
  · exact (congrFun (congrArg Prod.fst infoEq) payer).trans nonce
  · exact (congrArg Prod.snd infoEq).trans zero

theorem failedOwnFee (db : DB) (fresh : ∀ rev ∈ db.live, rev.id < db.nextId)
    (matching : balances db.current = s.accounts)
    (safe : Safe xs s) (source : payer ∈ xs) (dest : to ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) (halt : Halt) (extra : List Op)
    (failed : halt ≠ .success) (left : Nat) (remaining : left ≤ o.limit) :
    ∃ after u, nodeTransaction db payer to payer o extra halt left = some (after,u) ∧
      balances after.current payer + burned o u = balances db.current payer := by
  obtain ⟨after,u,hit,fits,agree,_⟩ := transactionAccounts db fresh matching safe source dest
    source ok halt extra (fun eq => False.elim (failed eq)) left remaining
  exact ⟨after,u,hit,by rw [agree, matching]; exact failedSelf ok fits to failed⟩

end Ghost.AccountJournal

#print axioms Ghost.AccountJournal.callApplied
#print axioms Ghost.AccountJournal.transactionAccounts
#print axioms Ghost.AccountJournal.failureState
#print axioms Ghost.AccountJournal.failedOwnFee
