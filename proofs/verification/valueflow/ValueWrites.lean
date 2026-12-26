import ValueProjection

namespace Ghost.ValueFlow

open Ghost.Opening (Holder Wallets credit debit)
open Ghost.TotalWords (Posting ledger words)

variable {w : Wallets} {a : Holder} {n : Nat} {b c : Escrow.Book}

theorem plus (b : Escrow.Book) (small : w a + n < 2^256) :
    inspect ⟨w,b⟩ [.add a n] = some ⟨credit w a n,b⟩ := by
  rw [inspect,singleton]
  simp [checked,small]

theorem minus (b : Escrow.Book) (enough : n ≤ w a) (small : w a < 2^256) :
    inspect ⟨w,b⟩ [.sub a n] = some ⟨debit w a n,b⟩ := by
  rw [inspect,singleton]
  simp [checked,enough,small]

theorem plusZero (w : Wallets) (a : Holder) : credit w a 0 = w := by
  simp only [credit,Nat.add_zero,Opening.updateSame]

theorem plusLimit (small : credit w a n a < 2^256) : w a + n < 2^256 := by
  simpa [credit,Opening.updated] using small

def counters (ps : List Posting) := ps.map Op.post

theorem inspectCounters (w : Wallets) (b : Escrow.Book) (ps : List Posting) :
    inspect ⟨w,b⟩ (counters ps) = (ledger b ps).map (fun e => View.mk w e) := by
  induction ps generalizing b with
  | nil => rfl
  | cons p ps ih =>
    simp only [counters, List.map_cons, inspect, interpret, checked, ledger]
    cases TotalWords.ideal b p with
    | none => rfl
    | some d => exact ih d

theorem written (w : Wallets) {ps : List Posting} (ok : ledger b ps = some c) :
    inspect ⟨w,b⟩ (counters ps) = some ⟨w,c⟩ := by
  rw [inspectCounters,ok]
  rfl

theorem incoming (w : Wallets) (room : b.incoming + n < 2^256) :
    inspect ⟨w,b⟩ [.post (.credit (words n))] =
    some ⟨w,{b with incoming := b.incoming+n}⟩ :=
  written w (TotalWords.credit b n room)

theorem outgoing (w : Wallets) (room : b.outgoing + n < 2^256) :
    inspect ⟨w,b⟩ [.post (.release (words n))] =
    some ⟨w,{b with outgoing := b.outgoing+n}⟩ :=
  written w (TotalWords.release b n room)

def deposit (counterFirst : Bool) (payer : Holder) (amount : Nat) : List Op :=
  let counter := Op.post (.credit (words amount))
  let pay := Op.sub payer amount
  if counterFirst then [counter,pay] else [pay,counter]

theorem funded (order : Bool) (enough : n ≤ w a) (fits : w a < 2^256)
    (room : b.incoming + n < 2^256) :
    inspect ⟨w,b⟩ (deposit order a n) =
    some ⟨debit w a n,{b with incoming := b.incoming+n}⟩ := by
  cases order with
  | true => exact sequence (incoming _ room) (minus _ enough fits)
  | false => exact sequence (minus _ enough fits) (incoming _ room)

#print axioms plus
#print axioms minus
#print axioms plusZero
#print axioms plusLimit
#print axioms inspectCounters
#print axioms written
#print axioms incoming
#print axioms outgoing
#print axioms funded

end Ghost.ValueFlow
