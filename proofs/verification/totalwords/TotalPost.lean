import TotalWrite

namespace Ghost.TotalWords

/-- Public deposit or recommit, withdrawal or fee, new reserve, and
    a payment, recommit, forfeiture or debit from the reserve. -/
inductive Posting where
  | credit (v : Counter)
  | release (v : Counter)
  | lock (v : Counter)
  | take (v : Counter)
  deriving DecidableEq, Repr

def action (s : Store) : Posting → Option Account
  | .credit v => addTotal s totalIn v
  | .release v => addTotal s totalOut v
  | .lock v => addTotal s totalEscrow v
  | .take v => subTotal s totalEscrow v

def ideal (b : Escrow.Book) : Posting → Option Escrow.Book
  | .credit v =>
      if b.incoming + value v < limit then
        some {b with incoming := b.incoming + value v}
      else none
  | .release v =>
      if b.outgoing + value v < limit then
        some {b with outgoing := b.outgoing + value v}
      else none
  | .lock v =>
      if b.held + value v < limit then
        some {b with held := b.held + value v}
      else none
  | .take v =>
      if value v ≤ b.held then some {b with held := b.held - value v}
      else none

theorem creditResult (s : Store) (v : Counter) :
    (addTotal s totalIn v).map (fun a => book (some a)) = ideal (book s) (.credit v) := by
  cases h : addTotal s totalIn v with
  | none =>
    have bad := (addFailed s totalIn v).mp h
    simp only [Option.map_none, ideal, book, if_neg (Nat.not_lt.mpr bad)]
  | some a =>
    obtain ⟨added, _, keep⟩ := addOk _ _ _ _ h
    have fits : read s totalIn + value v < limit := added ▸ bounded (some a) totalIn
    simp only [Option.map_some, ideal, book, if_pos fits, added, otherRead s _ totalOut a keep (by decide),
      otherRead s _ totalEscrow a keep (by decide)]

theorem releaseResult (s : Store) (v : Counter) :
    (addTotal s totalOut v).map (fun a => book (some a)) = ideal (book s) (.release v) := by
  cases h : addTotal s totalOut v with
  | none =>
    have bad := (addFailed s totalOut v).mp h
    simp only [Option.map_none, ideal, book, if_neg (Nat.not_lt.mpr bad)]
  | some a =>
    obtain ⟨added, _, keep⟩ := addOk _ _ _ _ h
    have fits : read s totalOut + value v < limit := added ▸ bounded (some a) totalOut
    simp only [Option.map_some, ideal, book, if_pos fits, added, otherRead s _ totalIn a keep (by decide),
      otherRead s _ totalEscrow a keep (by decide)]

theorem lockResult (s : Store) (v : Counter) :
    (addTotal s totalEscrow v).map (fun a => book (some a)) = ideal (book s) (.lock v) := by
  cases h : addTotal s totalEscrow v with
  | none =>
    have bad := (addFailed s totalEscrow v).mp h
    simp only [Option.map_none, ideal, book, if_neg (Nat.not_lt.mpr bad)]
  | some a =>
    obtain ⟨added, _, keep⟩ := addOk _ _ _ _ h
    have fits : read s totalEscrow + value v < limit := added ▸ bounded (some a) totalEscrow
    simp only [Option.map_some, ideal, book, if_pos fits, added, otherRead s _ totalIn a keep (by decide),
      otherRead s _ totalOut a keep (by decide)]

theorem takeResult (s : Store) (v : Counter) :
    (subTotal s totalEscrow v).map (fun a => book (some a)) = ideal (book s) (.take v) := by
  cases h : subTotal s totalEscrow v with
  | none =>
    have bad := (subFailed s totalEscrow v).mp h
    simp only [Option.map_none, ideal, book, if_neg (Nat.not_le.mpr bad)]
  | some a =>
    obtain ⟨taken, _, keep⟩ := subOk _ _ _ _ h
    have fits : value v ≤ read s totalEscrow := by omega
    have exactHeld : read (some a) totalEscrow = read s totalEscrow - value v := by omega
    simp only [Option.map_some, ideal, book, if_pos fits, exactHeld,
      otherRead s _ totalIn a keep (by decide), otherRead s _ totalOut a keep (by decide)]

theorem actionResult (s : Store) (p : Posting) :
    (action s p).map (fun a => book (some a)) = ideal (book s) p := by
  cases p with
  | credit v => exact creditResult s v
  | release v => exact releaseResult s v
  | lock v => exact lockResult s v
  | take v => exact takeResult s v

#print axioms creditResult
#print axioms releaseResult
#print axioms lockResult
#print axioms takeResult
#print axioms actionResult

end Ghost.TotalWords
