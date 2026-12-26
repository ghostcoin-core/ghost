import TotalPolicy

namespace Ghost.TotalWords

open Ghost.Opening Ghost.Supply Ghost.Journal

def realizable (a b : Escrow.Book) : Prop :=
  ∃ ps, ledger a ps = some b

theorem sameBook (b : Escrow.Book) : realizable b b := ⟨[], rfl⟩

theorem joinBooks {a b c : Escrow.Book} (x : realizable a b) (y : realizable b c) :
    realizable a c := by
  obtain ⟨ps, left⟩ := x
  obtain ⟨qs, right⟩ := y
  refine ⟨ps ++ qs, ?_⟩
  rw [ledgerAppend, left]
  exact right

def poolOf (b : Opening.Book) (reserve : Nat) : Escrow.Book :=
  ⟨b.incoming, b.outgoing, reserve⟩

theorem ordinary {K a b} (reserve : Nat) (h : Changes K a b) :
    realizable (poolOf a reserve) (poolOf b reserve) := by
  induction h with
  | unchanged => exact sameBook _
  | @deposit a b v ok =>
    unfold Opening.Book.lock at ok
    split at ok
    · rename_i allowed
      cases ok
      exact ⟨_, credit (poolOf a reserve) v allowed.2⟩
    · cases ok
  | @payment a b u r base proof fee ok =>
    unfold Opening.Book.pay at ok
    split at ok
    · rename_i allowed
      cases ok
      exact ⟨_, release (poolOf a reserve) u.debit allowed.2⟩
    · cases ok
  | together _ _ ih jh => exact joinBooks ih jh

theorem ordinaryStorage {K w f xs ops lost held slots}
    (ok : Safe xs (frameState f held slots lost))
    (checks : CallsChecked K w (ops.map Operation.call)) (cov : Covered xs f ops) :
    realizable (frameState f held slots lost).pool
      (frameState (lastFrame f ops) held slots (lost + volume retiredBy f ops)).pool := by
  have limit := ok.bound
  have start := ok.backed
  simp only [frameState] at start
  simp only [stock, frameState, Escrow.value] at limit
  have init : Backed (funds f) xs lost := by
    refine ⟨ok.distinct, ⟨start.covered, start.fits.1⟩, ?_⟩
    simp only [Money.book, Opening.Book.stock, Opening.Book.held]
    omega
  exact ordinary held (coveredHistory checks init cov)

theorem movement {xs : List Holder} {s t : State} (valid : Safe xs s) (h : Move xs s t) :
    realizable s.pool t.pool := by
  cases h with
  | ordinary checks cover => exact ordinaryStorage valid checks cover
  | @deposit s payer amount source funded room => exact ⟨_, credit s.pool amount room⟩
  | @lock s key entry fresh ok cover room =>
    exact ⟨_, locked s.pool entry cover valid.backed.fits.1 room⟩
  | @slot pre suf b key entry r who amount fee lost wallets ok room inBook pay =>
    have funded := Escrow.reserveSufficient valid.backed ok
    exact ⟨_, posted b entry r funded valid.backed.fits.2.2 room⟩
  | @fee s who total tip burn dest cover charged =>
    exact ⟨_, release s.pool total (Nat.lt_of_le_of_lt cover valid.backed.fits.1)⟩
  | transfer _ _ _ _ => exact sameBook _
  | discarded => exact sameBook _

theorem movements {xs : List Holder} {s t : State} (valid : Safe xs s) (h : Steps xs s t) :
    realizable s.pool t.pool := by
  induction h with
  | done => exact sameBook _
  | more step _ ih =>
    exact joinBooks (movement valid step) (ih ((oneMove valid step).safe valid))

#print axioms sameBook
#print axioms joinBooks
#print axioms ordinary
#print axioms ordinaryStorage
#print axioms movement
#print axioms movements

end Ghost.TotalWords
