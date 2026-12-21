import HintDecompose

namespace Ghost.Hint

variable {d : Values} {r : Row} {w : Int}

theorem useHintAgreement (f : Fields d) (e : Enabled d) :
    d.result = useHint d.hint (incoming d) := by
  have fit := upperBound f e
  rw [residue f e]
  unfold useHint raw
  rw [matchesDecompose f e,signFlag f e]
  dsimp only
  rw [parameters.2]
  rcases f.hint with off|on
  · rw [off,Int.zero_mul,Int.add_zero]
    simp only [Int.emod_eq_of_lt fit.1 fit.2,Int.zero_ne_one,false_and,if_false]
  · rw [on,Int.one_mul]
    by_cases h : lower d > 0
    · simp only [if_pos h, true_and, if_true]
      omega
    · simp only [if_neg h, true_and, if_true]
      omega

theorem incomingExact (f : Fields d) (e : Enabled d) (min : 0 ≤ w)
    (max : w ≤ q - 1 + half) (onWire : incoming d % (modulus : Int) = w) :
    incoming d = w := by
  have := inputRange f e
  unfold q half modulus at *
  omega

theorem matchesNative (ok : Valid r) (min : 0 ≤ w) (max : w ≤ q - 1 + half)
    (wire : incoming (read r) % (modulus : Int) = w) :
    packed r 70 6 = useHint (r 68) w := by
  have eq := useHintAgreement ok.fields ok.equations
  rw [incomingExact ok.fields ok.equations min max wire] at eq
  exact eq

theorem canonicalInput (ok : Valid r) (min : 0 ≤ w) (max : w < q)
    (wire : incoming (read r) % (modulus : Int) = w) :
    packed r 70 6 = useHint (r 68) w :=
  matchesNative ok min (by unfold half; omega) wire

theorem sameHintResult {s : Row} (a : Valid r) (b : Valid s)
    (min : 0 ≤ w) (max : w ≤ q - 1 + half)
    (left : incoming (read r) % (modulus : Int) = w)
    (right : incoming (read s) % (modulus : Int) = w)
    (same : r 68 = s 68) : packed r 70 6 = packed s 70 6 := by
  rw [matchesNative a min max left,matchesNative b min max right,same]

theorem hintResidue (h x : Int) : useHint h (x % q) = useHint h x := by
  simp only [useHint,decompose,Int.emod_emod]

theorem resultFits (ok : Valid r) :
    0 ≤ packed r 70 6 ∧ packed r 70 6 < 44 :=
  ⟨(resultBound ok.fields ok.equations).1,
    Int.lt_add_one_of_le (resultBound ok.fields ok.equations).2.1⟩

end Ghost.Hint

#print axioms Ghost.Hint.useHintAgreement
#print axioms Ghost.Hint.incomingExact
#print axioms Ghost.Hint.matchesNative
#print axioms Ghost.Hint.canonicalInput
#print axioms Ghost.Hint.sameHintResult
#print axioms Ghost.Hint.hintResidue
#print axioms Ghost.Hint.resultFits
