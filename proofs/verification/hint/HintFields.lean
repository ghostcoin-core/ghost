import HintEquations

namespace Ghost.Hint

structure Valid (r : Row) : Prop where
  bounds : ∀ i < 82, inField (r i)
  bits : bitCells r
  equations : Enabled (read r)

structure Fields (d : Values) : Prop where
  high : 0 ≤ d.high ∧ d.high < 64
  room : 0 ≤ d.room ∧ d.room < 64
  last : isBit d.last
  shifted : 0 ≤ d.shifted ∧ d.shifted < 262144
  slack : 0 ≤ d.slack ∧ d.slack < 262144
  pos : isBit d.pos
  distance : 0 ≤ d.distance ∧ d.distance < 131072
  hint : isBit d.hint
  wrap : inField d.wrap
  result : 0 ≤ d.result ∧ d.result < 64
  remaining : 0 ≤ d.remaining ∧ d.remaining < 64

variable {r : Row} {d : Values}

theorem Valid.bit (ok : Valid r) {i : Nat} (size : i < 82)
    (inv : i ≠ 13) (wrap : i ≠ 69) : isBit (r i) :=
  bitRange (ok.bounds i size) (ok.bits i size inv wrap)

theorem Valid.fields (ok : Valid r) : Fields (read r) := by
  refine ⟨width (fun j h => ?_),width (fun j h => ?_),ok.bit (by decide) (by decide) (by decide),
    width (fun j h => ?_),width (fun j h => ?_),ok.bit (by decide) (by decide) (by decide),
    width (fun j h => ?_),ok.bit (by decide) (by decide) (by decide),ok.bounds 69 (by decide),
    width (fun j h => ?_),width (fun j h => ?_)⟩
  all_goals exact ok.bit (by omega) (by omega) (by omega)

def low (d : Values) := d.shifted - 95231
def upper (d : Values) := d.high - d.last * 44
def lower (d : Values) := low d - d.last
def raw (d : Values) := upper d + d.hint * (d.pos * 2 - 1)

theorem highBound (f : Fields d) (e : Enabled d) :
    0 ≤ d.high ∧ d.high ≤ 44 ∧ d.room = 44 - d.high := by
  have := e.cap
  have := f.high
  have := f.room
  unfold modulus at *
  omega

theorem lowBound (f : Fields d) (e : Enabled d) :
    -half < low d ∧ low d ≤ half ∧ d.slack = 190463 - d.shifted := by
  have := e.centered
  have := f.shifted
  have := f.slack
  unfold low half modulus at *
  omega

theorem resultBound (f : Fields d) (e : Enabled d) :
    0 ≤ d.result ∧ d.result ≤ 43 ∧ d.remaining = 43 - d.result := by
  have := e.limit
  have := f.result
  have := f.remaining
  unfold modulus at *
  omega

theorem lastFlag (f : Fields d) (e : Enabled d) :
    d.last = if d.high = 44 then 1 else 0 := by
  have bits := f.last
  unfold isBit at bits
  have range := highBound f e
  split
  · rename_i h
    have eq := e.edgeInv
    rw [h,Int.sub_self,Int.zero_mul,Int.add_zero] at eq
    unfold modulus at eq
    omega
  · have eq := fieldProduct e.edge
    unfold modulus at eq
    omega

theorem upperBound (f : Fields d) (e : Enabled d) :
    0 ≤ upper d ∧ upper d < 44 := by
  have := highBound f e
  unfold upper
  rw [lastFlag f e]
  split <;> omega

theorem lowerBound (f : Fields d) (e : Enabled d) :
    -half ≤ lower d ∧ lower d ≤ half := by
  have := lowBound f e
  have bits := f.last
  unfold isBit at bits
  unfold lower
  omega

theorem beforeReduction (d : Values) :
    incoming d = d.high * 190464 + low d := by unfold incoming low; omega

theorem inputRange (f : Fields d) (e : Enabled d) :
    -half < incoming d ∧ incoming d ≤ q - 1 + half := by
  have := highBound f e
  have := lowBound f e
  rw [beforeReduction]
  unfold half q at *
  omega

end Ghost.Hint

#print axioms Ghost.Hint.Valid.bit
#print axioms Ghost.Hint.Valid.fields
#print axioms Ghost.Hint.highBound
#print axioms Ghost.Hint.lowBound
#print axioms Ghost.Hint.resultBound
#print axioms Ghost.Hint.lastFlag
#print axioms Ghost.Hint.upperBound
#print axioms Ghost.Hint.lowerBound
#print axioms Ghost.Hint.beforeReduction
#print axioms Ghost.Hint.inputRange
