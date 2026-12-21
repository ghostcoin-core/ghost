import ConstantColumns

namespace Ghost.Amounts

/-- Ordinary amount sub-system. The two nonzero selectors occur once,
    at the stated rows. A missing constant denotes a zero selector and
    zero literal. Field equality is equality of residues. -/
structure Gates (p : Word) (t : Trace) : Prop where
  bytes : ∀ i < 655, p i < 256
  canonical : ∀ r < 2048, ∀ c < 3890, t r c < modulus
  bits : ∀ r < 2048, ∀ i < 32, ∀ k < 8, bit (t r (3105 + 8*i + k))
  literals : ∀ r < 2048, ∀ i < 20, ∀ v, fixed r i = some v →
    hidden t r i % modulus = v.val % modulus
  input : ∀ j < 6, pair (hidden t 120) j % modulus = t 120 (3802+j) % modulus
  rest : ∀ j < 6, pair (hidden t 984) j % modulus = t 984 (3808+j) % modulus
  stable : ∀ r < 2047, ∀ c, 3802 ≤ c → c < 3814 →
    t (r+1) c % modulus = t r c % modulus
  outHigh : ∀ i < 20, p (163+i) % modulus = 0
  feeHigh : ∀ i < 20, p (195+i) % modulus = 0
  flags : ∀ r < 2048, ∀ i < 10, bit (t r (3814+i))
  pairs : ∀ r < 2048, ∀ i < 5, (t r (3814+2*i) * t r (3815+2*i)) % modulus = 0
  rows : Equations p (t 0)

theorem restrict {p t} (g : Gates p t) : Satisfies p t := by
  refine ⟨g.bytes,g.canonical,⟨g.bits 120 (by decide),?_,g.input⟩,
    ⟨g.bits 984 (by decide),?_,g.rest⟩,?_,?_,?_,
    g.flags 0 (by decide),g.pairs 0 (by decide),g.rows⟩
  · intro i hi
    exact g.literals 120 (by decide) i hi 0 (constants ⟨i,hi⟩).1
  · intro i hi
    exact g.literals 984 (by decide) i hi 0 (constants ⟨i,hi⟩).2
  · intro r hr c hc upper
    have a := g.stable r hr c hc upper
    rwa [Nat.mod_eq_of_lt (g.canonical _ (by omega) _ (by omega)),
      Nat.mod_eq_of_lt (g.canonical _ (by omega) _ (by omega))] at a
  · intro i hi
    have h := g.outHigh i hi
    rwa [Nat.mod_eq_of_lt (Nat.lt_trans (g.bytes _ (by omega)) (by decide : 256 < modulus))] at h
  · intro i hi
    have h := g.feeHigh i hi
    rwa [Nat.mod_eq_of_lt (Nat.lt_trans (g.bytes _ (by omega)) (by decide : 256 < modulus))] at h

theorem flagAcross (x : Parts) (r c : Nat) (hc : 3814 ≤ c) : filled x r c = grid x 0 c := by
  rw [sameUpper _ _ _ (by omega)]
  simp only [grid,if_neg (show ¬c < 3361 by omega)]

theorem fillGates (x : Parts) (bound : x.sum < 2^96) : Gates (pub x) (filled x) := by
  have h := constructed x bound
  refine ⟨h.bytes,fun r _ c _ => size x r c,fun r _ i hi k => everyBit x r i k hi,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r _ i hi v pin
    rw [literals bound hi pin]
  · intro j hj
    simp only [sameSelected x (Or.inl rfl : 120 = 120 ∨ 120 = 984)]
    exact h.input.tie j hj
  · intro j hj
    simp only [sameSelected x (Or.inr rfl : 984 = 120 ∨ 984 = 984)]
    exact h.rest.tie j hj
  · intro r _ c hc _
    rw [sameUpper _ _ _ hc,sameUpper _ _ _ hc,steady x r c hc]
  · intro i hi
    rw [h.outHigh i hi]
    rfl
  · intro i hi
    rw [h.feeHigh i hi]
    rfl
  · intro r _ i hi
    rw [flagAcross _ _ _ (by omega)]
    exact h.carryBits i hi
  · intro r _ i hi
    rw [flagAcross _ _ _ (by omega),flagAcross _ _ _ (by omega)]
    exact h.exclusive i hi
  · exact ⟨h.rows.limb0,h.rows.limb1,h.rows.limb2,h.rows.limb3,h.rows.limb4,h.rows.limb5⟩

theorem readFilled {x : Parts} (fit : x.sum < 2^96) :
    Records (pub x) (filled x) x.sum x := by
  exact reports fit

theorem exactGates (input : Nat) (x : Parts) :
    (∃ p t, Gates p t ∧ Records p t input x) ↔
      input < 2^96 ∧ input = x.pay + x.rest + x.fee := by
  constructor
  · rintro ⟨p,t,h,values⟩
    exact (exactRange ..).mp ⟨p,t,restrict h,values⟩
  · rintro ⟨w,e⟩
    have ok : x.sum < 2^96 := by rwa [e] at w
    rw [e]
    exact ⟨pub x,filled x,fillGates x ok,readFilled ok⟩

theorem extend {n x} (h : Possible n x) : ∃ p t, Gates p t ∧ Records p t n x :=
  (exactGates ..).mpr ((exactRange ..).mp h)

end Ghost.Amounts

#print axioms Ghost.Amounts.restrict
#print axioms Ghost.Amounts.flagAcross
#print axioms Ghost.Amounts.fillGates
#print axioms Ghost.Amounts.readFilled
#print axioms Ghost.Amounts.exactGates
#print axioms Ghost.Amounts.extend
