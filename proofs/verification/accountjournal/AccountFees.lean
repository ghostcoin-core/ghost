import AccountPayment

namespace Ghost.AccountJournal

open Ghost.Supply (State Safe)
open Ghost.GasFees (Offer Usage Halt Eligible applied kept reserve settle callState
  net reward balanceAt burned failedSelf charged refund noCounter exhausted)

variable {xs : List Address} {s : State} {payer to beneficiary : Address}
  {o : Offer} {pool : Nat}

-- A storage operation can change the refund counter without touching
-- balances. Allow any number of the projected counter increments.
def refundOnly (xs : List Op) := ∀ x ∈ xs, ∃ n, x = .refund n

theorem refundKeeps (xs : List Op) (only : refundOnly xs) (w : Work) :
    balances (writes w xs) = balances w ∧ nonceAt (writes w xs) = nonceAt w := by
  induction xs generalizing w with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨n,rfl⟩ := only x (by simp)
    exact ih (fun x mem => only x (List.mem_cons_of_mem _ mem)) (nodeWrite w (.refund n))

theorem refundTail (w : Work) (payer to : Address) (n : Nat) (xs : List Op)
    (only : refundOnly xs) :
    let result := writes w (nodeCallOps w payer to n xs)
    let base := writes w (nodeCallOps w payer to n [])
    balances result = balances base ∧ nonceAt result = nonceAt base := by
  unfold nodeCallOps
  dsimp only
  split
  · split
    · exact ⟨rfl,rfl⟩
    exact refundKeeps xs only (nodeWrite
      (nodeWrite (nodeWrite w (.make to)) (.sub payer n)) (.add to n))
  exact refundKeeps xs only (nodeWrite (nodeWrite w (.sub payer n)) (.add to n))

theorem transferNonce (w : Work) (payer to : Address) (n : Nat) :
    nonceAt (writes w (nodeCallOps w payer to n [])) = nonceAt w := by
  have sent (s : Work) :
      nonceAt (nodeWrite (nodeWrite s (.sub payer n)) (.add to n)) = nonceAt s :=
    congrArg Prod.fst ((addInfo _ _ _).trans (subInfo _ _ _))
  unfold nodeCallOps
  dsimp only
  split
  next missing =>
    split
    · rfl
    have created : nodeEnsure w.journal to = nodeCreate w.journal to := if_pos missing
    have preserved := ensureInfo w.journal to
    rw [created] at preserved
    exact (sent (nodeWrite w (.make to))).trans (congrArg Prod.fst preserved)
  exact sent w

theorem callNonce (s : DB) (payer to : Address) (amount : Nat) (xs : List Op)
    (halt : Halt) (plain : halt = .success → refundOnly xs)
    (fresh : ∀ rev ∈ s.live, rev.id < s.nextId) (after : DB)
    (ok : nodeCall s payer to amount xs halt = some after) :
    nonceAt after.current = nonceAt s.current := by
  by_cases success : halt = .success
  · simp [nodeCall,success] at ok
    subst after
    exact (refundTail _ _ _ _ _ (plain success)).2.trans (transferNonce _ _ _ _)
  rw [failedFrame _ _ _ _ _ _ success fresh] at ok
  obtain rfl := Option.some.inj ok
  rfl

theorem transactionNonce (s : DB) (payer to miner : Address) (o : Offer)
    (xs : List Op) (halt : Halt) (left : Nat) (after : DB) (u : Usage)
    (plain : halt = .success → refundOnly xs)
    (fresh : ∀ rev ∈ s.live, rev.id < s.nextId)
    (ok : nodeTransaction s payer to miner o xs halt left = some (after,u)) :
    nonceAt after.current payer = (nonceAt s.current payer + 1) % gasWord := by
  let start := {s with current := nodePrepaid s.current payer o}
  cases called : nodeCall start payer to o.value xs halt with
  | none =>
    simp [nodeTransaction,show {s with current := nodePrepaid s.current payer o} = start from rfl,called] at ok
  | some frame =>
    have keep := callNonce start payer to o.value xs halt plain fresh frame called
    simp [nodeTransaction,show {s with current := nodePrepaid s.current payer o} = start from rfl,called] at ok
    obtain ⟨rfl,rfl⟩ := ok
    have paid := payInfo frame.current payer miner o (nodeUsage frame.current halt left)
    exact (congrFun (congrArg Prod.fst paid) payer).trans
      ((congrFun keep payer).trans (paidCounter s.current payer o).1)

theorem callApplied (db : DB) (fresh : ∀ rev ∈ db.live, rev.id < db.nextId)
    (matching : balances db.current = s.accounts)
    (safe : Safe xs s) (source : payer ∈ xs) (dest : to ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) (halt : Halt) (extra : List Op)
    (plain : halt = .success → refundOnly extra) :
    let paid := {db with current := nodePrepaid db.current payer o}
    ∃ after, nodeCall paid payer to o.value extra halt = some after ∧
      balances after.current = (callState s payer to o halt).accounts := by
  have debit := prepayLedger _ matching safe source ok
  let paid := {db with current := nodePrepaid db.current payer o}
  by_cases success : halt = .success
  · refine ⟨execute (nodeSnapshot paid).2 (nodeCallOps paid.current payer to o.value extra),
      by simp [paid,nodeCall,success], ?_⟩
    rw [callState, if_pos success]
    exact (refundTail _ _ _ _ extra (plain success)).1.trans (transferLedger _ debit safe source dest ok)
  · refine ⟨_,failedFrame paid payer to o.value extra halt success fresh,?_⟩
    rw [callState,if_neg success]
    exact debit

-- The failure cases permit arbitrary tentative balance, account and
-- refund edits. On success the transfer is the only balance change.
theorem transactionAccounts (db : DB) (fresh : ∀ rev ∈ db.live, rev.id < db.nextId)
    (matching : balances db.current = s.accounts)
    (safe : Safe xs s) (source : payer ∈ xs) (dest : to ∈ xs) (miner : beneficiary ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) (halt : Halt) (extra : List Op)
    (plain : halt = .success → refundOnly extra) (left : Nat) (remaining : left ≤ o.limit) :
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

#print axioms Ghost.AccountJournal.refundKeeps
#print axioms Ghost.AccountJournal.refundTail
#print axioms Ghost.AccountJournal.transferNonce
#print axioms Ghost.AccountJournal.callNonce
#print axioms Ghost.AccountJournal.transactionNonce
#print axioms Ghost.AccountJournal.callApplied
#print axioms Ghost.AccountJournal.transactionAccounts
#print axioms Ghost.AccountJournal.failureState
#print axioms Ghost.AccountJournal.failedOwnFee
