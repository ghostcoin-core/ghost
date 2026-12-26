import ValueGas

namespace Ghost.ValueFlow

open Ghost.Opening (Holder)
open Ghost.AccountJournal (DB balances nodeTransaction transactionAccounts refundOnly)
open Ghost.GasFees (Offer Halt Eligible applied)
open Ghost.Supply (State Safe)

variable {xs : List Holder} {s : State} {payer to miner : Holder} {o : Offer} {pool : Nat}

-- The two interpreters expose different state. Compare precisely the
-- balances and total words, leaving nonce, warmth and refunds to the
-- account-journal and gas proofs.
theorem accountFrame (db : DB) (ts : TotalWords.Store)
    (fresh : ∀ rev ∈ db.live, rev.id < db.nextId)
    (matching : observe ⟨db.current,ts⟩ = view s)
    (start : Safe xs s) (src : payer ∈ xs) (dest : to ∈ xs) (inside : miner ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) (halt : Halt) (extra : List AccountJournal.Op)
    (plainCallOnly : halt = .success → refundOnly extra)
    (left : Nat) (remaining : left ≤ o.limit) :
    ∃ after u m, nodeTransaction db payer to miner o extra halt left = some (after,u) ∧
      run ⟨db.current,ts⟩ (metered payer miner o u (call payer to o halt)) = some m ∧
      observe m = observe ⟨after.current,ts⟩ ∧
      observe m = view (applied s payer to miner o u halt) ∧
      u.left ≤ o.limit ∧ Supply.Steps xs s (applied s payer to miner o u halt) := by
  have before := congrArg View.balances matching
  obtain ⟨after,u,done,valid,accounts,_⟩ :=
    transactionAccounts db fresh before start src dest inside ok halt extra plainCallOnly left remaining
  obtain ⟨m,runOk,e⟩ := exactRun matching (plain start src dest inside ok valid halt)
  refine ⟨after,u,m,done,runOk,?_,e,valid,GasFees.ledgerSteps src dest inside ok valid halt⟩
  have poolMatch := congrArg View.pool matching
  change TotalWords.book ts = s.pool at poolMatch
  rw [e]
  change view _ = View.mk (balances after.current) (TotalWords.book ts)
  rw [accounts,poolMatch]
  unfold applied GasFees.settle GasFees.callState
  split <;> rfl

theorem actualReceipt (db : DB) (ts : TotalWords.Store)
    (fresh : ∀ rev ∈ db.live, rev.id < db.nextId)
    (matching : observe ⟨db.current,ts⟩ = view s)
    (start : Safe xs s) (src : payer ∈ xs) (dest : to ∈ xs) (inside : miner ∈ xs)
    (ok : Eligible o (s.accounts payer) pool) (halt : Halt) (extra : List AccountJournal.Op)
    (plainCallOnly : halt = .success → refundOnly extra)
    (left : Nat) (remaining : left ≤ o.limit) {before limit : Nat}
    (allocated : before + pool = limit) (width : limit < 2^64) :
    ∃ after u, nodeTransaction db payer to miner o extra halt left = some (after,u) ∧
      observe ⟨after.current,ts⟩ = view (applied s payer to miner o u halt) ∧
      before + GasFees.charged o u < 2^64 ∧
      before + GasFees.charged o u +
        GasFees.returnGas o u (GasFees.buy o (s.accounts payer) pool).pool = limit := by
  obtain ⟨after,u,m,done,_,visible,eq,valid,_⟩ :=
    accountFrame db ts fresh matching start src dest inside ok halt extra plainCallOnly left remaining
  exact ⟨after,u,done,visible.symm.trans eq, GasFees.receiptBudget ok valid allocated width⟩

#print axioms accountFrame
#print axioms actualReceipt

end Ghost.ValueFlow
