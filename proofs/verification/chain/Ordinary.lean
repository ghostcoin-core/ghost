import Combined

namespace Ghost.Supply

open Ghost.Opening Ghost.Journal

def frameState (f : Frame Notice) (held : Nat) (slots : Escrow.Slots) (lost : Nat) : State :=
  ⟨(funds f).accounts, ⟨(funds f).incoming, (funds f).outgoing, held⟩, slots, lost⟩

theorem ordinaryBatch {K w f xs ops lost held slots}
    (ok : Safe xs (frameState f held slots lost))
    (checks : CallsChecked K w (ops.map Operation.call))
    (cover : Covered xs f ops) :
    Unchanged xs (frameState f held slots lost)
      (frameState (lastFrame f ops) held slots (lost + volume retiredBy f ops)) := by
  have start := ok.backed
  have limit := ok.bound
  simp only [frameState] at start
  simp only [stock, frameState, Escrow.value] at limit
  have initial : Backed (funds f) xs lost := by
    refine ⟨ok.distinct, ⟨start.covered, start.fits.1⟩, ?_⟩
    simp only [Money.book, Book.stock, Book.held]
    omega
  obtain ⟨legal, same⟩ := commonBook checks initial cover
  refine ⟨?_, Nat.le_add_right .., ?_⟩
  · simp only [stock, frameState, Escrow.value]
    simp only [Money.book, Book.stock, Book.held] at same
    omega
  · refine ⟨⟨legal.2, Nat.lt_of_le_of_lt legal.1 legal.2, start.fits.2.2⟩,
      legal.1, start.exactReserve, start.unique, start.valid⟩

end Ghost.Supply

#print axioms Ghost.Supply.ordinaryBatch
