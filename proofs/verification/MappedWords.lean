import MappedCells

namespace Ghost.Variants

variable {l : Layout} {p u v : Word} {t : Trace} {r i b : Nat}

theorem sameBit (l : Layout) (t : Trace) (r : Nat) (hi : i < 32) {k} (hk : k < 8) :
    grid l t r (3105 + 8 * i + k) = t (source l r) (3105 + 8 * i + k) :=
  if_pos (by omega)

theorem sameOctet (l : Layout) (t : Trace) (r : Nat) (hi : i < 32) :
    hidden (grid l t) r i = hidden t (source l r) i := by
  unfold hidden octet
  simp only [sameBit l t r hi (by decide : 0 < 8), sameBit l t r hi (by decide : 1 < 8),
    sameBit l t r hi (by decide : 2 < 8), sameBit l t r hi (by decide : 3 < 8),
    sameBit l t r hi (by decide : 4 < 8), sameBit l t r hi (by decide : 5 < 8),
    sameBit l t r hi (by decide : 6 < 8), sameBit l t r hi (by decide : 7 < 8)]

theorem movePrivate (upper : b ≤ 3808) (ok : PrivateRow t (source l r) b) :
    PrivateRow (grid l t) r b := by
  constructor
  · intro i hi k hk
    rw [sameBit l t r hi hk]
    exact ok.bits i hi k hk
  · intro i hi
    rw [sameOctet l t r (by omega)]
    exact ok.high i hi
  · intro j hj
    unfold pair
    rw [sameOctet l t r (by omega),sameOctet l t r (by omega)]
    have cell : grid l t r (b+j) = t (source l r) (b+j) := if_pos (by omega)
    rw [cell]
    exact ok.tie j hj

theorem outByte (l : Layout) (p : Word) (hi : i < 32) :
    view l p (163 + i) = p (l.payout + i) := by
  simp [view, show 163+i < 227 by omega]

theorem feeByte (p : Word) (good : Placed l) (hi : i < 32) :
    view l p (195 + i) = p (l.fee + i) := by
  unfold view
  rw [if_pos (by omega)]
  unfold Placed at good
  congr 1
  omega

theorem sameAmount (agree : ∀ i < 32, u i = v i) : amount u = amount v := by
  suffices all : ∀ n ≤ 32, readBE u n = readBE v n from all 32 (by decide)
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih => rw [readBE, readBE, agree n (by omega), ih (by omega)]

theorem privateWord (l : Layout) (t : Trace) (r : Nat) :
    amount (hidden (grid l t) r) = amount (hidden t (source l r)) :=
  sameAmount fun _ hi => sameOctet l t r hi

theorem publicWords (p : Word) (good : Placed l) :
    amount (published (view l p) 163) = amount (published p l.payout) ∧
    amount (published (view l p) 195) = amount (published p l.fee) :=
  ⟨sameAmount fun _ hi => outByte l p hi, sameAmount fun _ hi => feeByte p good hi⟩

end Ghost.Variants

#print axioms Ghost.Variants.sameBit
#print axioms Ghost.Variants.sameOctet
#print axioms Ghost.Variants.movePrivate
#print axioms Ghost.Variants.outByte
#print axioms Ghost.Variants.feeByte
#print axioms Ghost.Variants.sameAmount
#print axioms Ghost.Variants.privateWord
#print axioms Ghost.Variants.publicWords
