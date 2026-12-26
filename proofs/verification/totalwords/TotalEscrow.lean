import TotalRun

namespace Ghost.TotalWords

open Ghost.Escrow (Book Slot Request)

def opening (v : Nat) : List Posting := [.release (words v), .lock (words v)]

def request (s : Slot) (r : Request) : List Posting :=
  .take (words (r.amount s)) ::
    match r with
    | .recommit v => [.credit (words v)]
    | _ => []

theorem credit (b : Book) (n : Nat) (room : b.incoming + n < limit) :
    ledger b [.credit (words n)] = some {b with incoming := b.incoming+n} := by
  have nfit : n < limit := by omega
  simp [ledger, ideal, fitsWords nfit, room]

theorem release (b : Book) (n : Nat) (room : b.outgoing + n < limit) :
    ledger b [.release (words n)] = some {b with outgoing := b.outgoing+n} := by
  have nfit : n < limit := by omega
  simp [ledger, ideal, fitsWords nfit, room]

theorem locked (b : Book) (s : Slot) (covered : b.outgoing + s.locked ≤ b.incoming)
    (incoming : b.incoming < limit) (room : b.held + s.locked < limit) :
    ledger b (opening s.locked) = some (Escrow.enter b s) := by
  have valid : s.locked < limit := by omega
  have fits : b.outgoing + s.locked < limit := by omega
  simp [opening, ledger, ideal, fitsWords valid, fits, room, Escrow.enter]

theorem openIff (b : Book) (v : Nat) (fits : v < limit) :
    ledger b (opening v) ≠ none ↔ b.outgoing + v < limit ∧ b.held + v < limit := by
  simp only [opening, ledger, ideal, fitsWords fits]
  split <;> simp_all <;> omega

theorem openRollback (s : Store) (v : Nat) (fits : v < limit)
    (failed : limit ≤ (book s).outgoing + v ∨ limit ≤ (book s).held + v) :
    settle true s (opening v) = s := by
  have bad : ledger (book s) (opening v) = none := by
    have h := openIff (book s) v fits
    by_cases e : ledger (book s) (opening v) = none
    · exact e
    · have both := h.mp e
      omega
  exact failedPrefix s (opening v) [] bad

theorem posted (b : Book) (s : Slot) (r : Request)
    (enough : r.amount s ≤ b.held) (width : b.held < limit)
    (room : b.incoming + r.returned < limit) :
    ledger b (request s r) = some (Escrow.post b s r) := by
  have valid : r.amount s < limit := Nat.lt_of_le_of_lt enough width
  cases r <;> simp only [Request.amount, Request.returned] at enough room valid <;>
    simp [request, ledger, ideal, Request.amount, Request.returned, Escrow.post,
      fitsWords valid, enough, room]

theorem recommitRollback (s : Store) (entry : Slot) (v : Nat) (fits : v < limit)
    (failed : (book s).held < v ∨ limit ≤ (book s).incoming+v) :
    settle true s (request entry (.recommit v)) = s := by
  have bad : ledger (book s) (request entry (.recommit v)) = none := by
    rcases failed with short | full
    · simp [request, ledger, ideal, Request.amount, fitsWords fits, Nat.not_le.mpr short]
    · by_cases ok : v ≤ (book s).held <;>
        simp [request, ledger, ideal, Request.amount, fitsWords fits, ok, Nat.not_lt.mpr full]
  exact failedPrefix s (request entry (.recommit v)) [] bad

#print axioms credit
#print axioms release
#print axioms locked
#print axioms openIff
#print axioms openRollback
#print axioms posted
#print axioms recommitRollback

end Ghost.TotalWords
