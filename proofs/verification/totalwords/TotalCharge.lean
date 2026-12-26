import TotalGuard

namespace Ghost.TotalWords

theorem postedReserve (s : Escrow.Slot) (r : Escrow.Request) : operate s r = request s r := by
  cases r <;> rfl

theorem directRelease (b : Escrow.Book) (v : Counter) (room : b.outgoing + value v < limit) :
    ledger b [.release v] = some {b with outgoing := b.outgoing + value v} := by
  simp [ledger, ideal, room]

theorem storedDeposit (s : Store) (v : Counter) (room : (book s).incoming + value v < limit) :
    ∃ t, execute s (deposit v) = some t ∧
      book t = {(book s) with incoming := (book s).incoming + value v} := by
  apply (success _ _ _).mp
  simpa only [deposit, wordsValue] using credit (book s) (value v) room

theorem storedDataDeposit (s : Store) (room : (book s).incoming + Opening.nodeReserve < limit) :
    ∃ t, execute s depositData = some t ∧
      book t = {(book s) with incoming := (book s).incoming + Opening.nodeReserve} := by
  rw [← reserveExact] at room ⊢
  exact storedDeposit s reserveAmount room

theorem storedCoin (s : Store) (out fee : Counter)
    (ow : value out < 2^96) (fw : value fee < 2^96) (ok : acceptsCoin s out fee) :
    ∃ t, execute s (revealCoin out fee) = some t ∧
      book t = {(book s) with outgoing := (book s).outgoing + (value out + value fee)} := by
  have bound := Nat.lt_of_le_of_lt ((coinGate s out fee ow fw).mp ok) (bookFits s).1
  rw [← needExact out fee ow fw] at bound ⊢
  exact (success _ _ _).mp (directRelease _ _ bound)

theorem storedData (s : Store) (ok : acceptsData s) :
    ∃ t, execute s revealData = some t ∧
      book t = {(book s) with outgoing := (book s).outgoing + Opening.nodeReserve} := by
  have bound := Nat.lt_of_le_of_lt ((dataGate s).mp ok) (bookFits s).1
  rw [← reserveExact] at bound ⊢
  exact (success _ _ _).mp (directRelease _ _ bound)

def afterPolicy (b : Escrow.Book) (out fee : Counter) : Escrow.Book :=
  ⟨b.incoming, b.outgoing + (value out + value fee), b.held + value out⟩

theorem policyLedger (s : Store) (out fee : Counter)
    (ow : value out < 2^96) (fw : value fee < 2^96) (ok : acceptsPolicy s out fee)
    (room : (book s).held + value out < limit) :
    ledger (book s) (revealPolicy out fee) = some (afterPolicy (book s) out fee) := by
  have fits : (book s).outgoing + (value out + value fee) < limit :=
    Nat.lt_of_le_of_lt ((policyGate s out fee ow fw).mp ok) (bookFits s).1
  have direct : (book s).outgoing + value out < limit := by omega
  by_cases zero : value out = 0
  · rw [zero, Nat.zero_add] at fits
    simp [revealPolicy, zero, directRelease _ _ fits, afterPolicy]
  · simp [revealPolicy, zero, openSlot, ledger, ideal, direct, room, Nat.add_assoc, fits, afterPolicy]

theorem storedPolicy (s : Store) (out fee : Counter)
    (ow : value out < 2^96) (fw : value fee < 2^96) (ok : acceptsPolicy s out fee)
    (room : (book s).held + value out < limit) :
    ∃ t, execute s (revealPolicy out fee) = some t ∧ book t = afterPolicy (book s) out fee :=
  (success _ _ _).mp (policyLedger _ _ _ ow fw ok room)

theorem noRoom (s : Store) (out fee : Counter)
    (full : limit ≤ (book s).held + value out) :
    settle true s (revealPolicy out fee) = s := by
  have positive : value out ≠ 0 := by
    have bound := (bookFits s).2.2
    unfold limit at full
    omega
  have failed : ledger (book s) (opening (value out)) = none := by
    apply Classical.byContradiction
    intro done
    exact Nat.not_lt.mpr full ((openIff _ _ (valueLt out)).mp done).2
  have rolled := failedPrefix s _ [.release fee] failed
  simpa only [revealPolicy, if_neg positive, opening, wordsValue, openSlot] using rolled

#print axioms postedReserve
#print axioms directRelease
#print axioms storedDeposit
#print axioms storedDataDeposit
#print axioms storedCoin
#print axioms storedData
#print axioms policyLedger
#print axioms storedPolicy
#print axioms noRoom

end Ghost.TotalWords
