import MakeTrace

namespace Ghost.Amounts

theorem privateFields (x : Parts) (r base n : Nat)
    (sel : r = 120 ∧ n = x.sum ∨ r = 984 ∧ n = x.rest)
    (onRow : ∀ i < 6, grid x r (base+i) = limb n i)
    (small : n < 2^96) : PrivateRow (grid x) r base := by
  constructor
  · intro i hi k hk
    rw [selectedRow x r n sel i k hi hk]
    exact fieldBit (bitBelow _ _)
  · intro i hi
    rw [selectedByte x r n sel i (by omega),zeros small hi]
    rfl
  · intro j hj
    rw [onRow j hj,← bytePair n j hj]
    unfold pair
    rw [selectedByte x r n sel _ (by omega),selectedByte x r n sel _ (by omega)]

theorem inputFields (x : Parts) (bound : x.sum < 2^96) : PrivateRow (grid x) 120 3802 := by
  apply privateFields x _ _ x.sum (.inl ⟨rfl,rfl⟩) _ bound
  intro i hi
  simp [grid,show ¬3802+i < 3105 by omega,show ¬3802+i < 3361 by omega,
    show ¬3802+i < 3802 by omega,show 3802+i < 3808 by omega]

theorem restFields (x : Parts) (bound : x.sum < 2^96) : PrivateRow (grid x) 984 3808 := by
  apply privateFields x _ _ x.rest (.inr ⟨rfl,rfl⟩) _ (by unfold Parts.sum at bound; omega)
  intro i hi
  simp [grid,show ¬3808+i < 3105 by omega,show ¬3808+i < 3361 by omega,
    show ¬3808+i < 3802 by omega,show ¬3808+i < 3808 by omega,show 3808+i < 3814 by omega]

theorem flagCells (x : Parts) {i : Nat} (hi : i < 10) :
    bit (grid x 0 (3814+i)) := by
  apply fieldBit
  simp only [grid,if_neg (show ¬3814+i < 3105 by omega),if_neg (show ¬3814+i < 3361 by omega),
    if_neg (show ¬3814+i < 3802 by omega),if_neg (show ¬3814+i < 3808 by omega),
    if_neg (show ¬3814+i < 3814 by omega),if_pos (show 3814+i < 3824 by omega)]
  split
  · exact firstFlag _ _
  · exact nextFlag _ _

theorem flagPair (x : Parts) {i : Nat} (hi : i < 5) :
    grid x 0 (3814+2*i) = lowFlag x (i+1) ∧ grid x 0 (3815+2*i) = highFlag x (i+1) := by
  constructor <;> unfold grid <;> repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]
  all_goals congr 1 <;> omega

theorem noOverlap (x : Parts) {i : Nat} (hi : i < 5) :
    (grid x 0 (3814+2*i) * grid x 0 (3815+2*i)) % modulus = 0 := by
  rw [(flagPair x hi).1,(flagPair x hi).2,separate]
  rfl

theorem assemble (x : Parts) (bound : x.sum < 2^96) (rows : Equations (pub x) (grid x 0)) :
    Satisfies (pub x) (grid x) := by
  refine ⟨fun i _ => publicByte _ i,fun r _ c _ => fieldSize x r c,
    inputFields _ bound,restFields _ bound,fun r _ c hc _ => steady x r c hc,
    ?_,?_,fun _ => flagCells x,fun _ => noOverlap x,rows⟩
  · intro i hi
    exact (extractPay x (show i < 32 by omega)).trans (zeros (by unfold Parts.sum at bound; omega) hi)
  · intro i hi
    exact (extractFee x (show i < 32 by omega)).trans (zeros (by unfold Parts.sum at bound; omega) hi)

end Ghost.Amounts

#print axioms Ghost.Amounts.privateFields
#print axioms Ghost.Amounts.inputFields
#print axioms Ghost.Amounts.restFields
#print axioms Ghost.Amounts.flagCells
#print axioms Ghost.Amounts.flagPair
#print axioms Ghost.Amounts.noOverlap
#print axioms Ghost.Amounts.assemble
