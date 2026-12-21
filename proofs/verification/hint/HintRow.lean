import HintExistence
import HintOutput

namespace Ghost.Hint

variable {r s w h : Row}

theorem cellsDetermine (same : ∀ i < 82, r i = s i) :
    read r = read s := by
  unfold read
  congr 1
  all_goals first
    | exact same _ (by decide)
    | exact localPack (fun i lt => same _ (by omega))

theorem sameCells (same : ∀ i < 82, r i = s i) (ok : Valid s) : Valid r := by
  constructor
  · intro i lt
    rw [same i lt]
    exact ok.bounds i lt
  · intro i lt inv wrap
    rw [same i lt]
    exact ok.bits i lt inv wrap
  · rw [cellsDetermine same]
    exact ok.equations

def construct (w h : Row) : Row := fun i => encode (w (i/82)) (h (i/82)) (i%82)

theorem slice (w h : Row) (j i : Nat) (within : i < 82) :
    lane (construct w h) j i = encode (w j) (h j) i := by
  unfold lane construct
  rw [show (82*j+i)/82 = j by omega,show (82*j+i)%82 = i by omega]

theorem realize (inputs : ∀ j < 8, 0 ≤ w j ∧ w j ≤ q - 1 + half)
    (bits : ∀ j < 8, isBit (h j)) : RowMatches (construct w h) w h := by
  have value := fun j (lt : j < 8) => honest (inputs j lt).1 (inputs j lt).2 (bits j lt)
  refine ⟨fun j lt => sameCells (slice w h j) (value j lt).1,inputs,?_,?_⟩
  · intro j lt
    rw [cellsDetermine (slice w h j)]
    exact (value j lt).2.1
  · intro j lt
    rw [slice w h j _ (by decide)]
    exact (value j lt).2.2

theorem packedSpecification (inputs : ∀ j < 8, 0 ≤ w j ∧ w j ≤ q - 1 + half)
    (bits : ∀ j < 8, isBit (h j)) :
    (∃ r, RowMatches r w h) ∧
    ∀ r, RowMatches r w h →
      word r = expected w h 8 ∧ bitCount r 8 = total h 8 ∧
      limb r 0 = expected w h 8 % 65536 ∧
      limb r 1 = expected w h 8 / 65536 % 65536 ∧
      limb r 2 = expected w h 8 / 4294967296 := by
  refine ⟨⟨_,realize inputs bits⟩,fun r valid => ?_⟩
  exact ⟨allResults valid,(combined valid).2.1,extractedLimbs valid⟩

theorem tie : decompose half = (0,half) ∧ decompose (half+1) = (1,1-half) := by decide
theorem edgeCase : decompose (q-1) = (0,-1) ∧ decompose q = (0,0) := by decide
theorem signs : useHint 1 0 = 43 ∧ useHint 1 1 = 1 ∧ useHint 1 (q-1) = 43 := by decide
theorem upperEdge : useHint 1 (q-1+half) = 1 ∧ useHint 0 (q-1+half) = 0 := by decide

end Ghost.Hint

#print axioms Ghost.Hint.cellsDetermine
#print axioms Ghost.Hint.sameCells
#print axioms Ghost.Hint.slice
#print axioms Ghost.Hint.realize
#print axioms Ghost.Hint.packedSpecification
#print axioms Ghost.Hint.tie
#print axioms Ghost.Hint.edgeCase
#print axioms Ghost.Hint.signs
#print axioms Ghost.Hint.upperEdge
