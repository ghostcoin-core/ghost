import StreamLimit

namespace Ghost.StreamPaths
open Ghost.Opening Ghost.Opening.Frontier

-- Actual push runs a fixed number of joins, then assigns left[height].
-- The model splits the array into ordinary slots and a finalRoot field.
def pushSlots (K : Hash) (tag : List Nat) (f : Front) (first : Offsets) (top : Nat) :
    Nat → Nat → Node → Plan
  | 0, l, cur =>
    let next := if l = top then {f with finalRoot := cur.hash}
      else {f with slots := patch f.slots l cur.hash}
    ⟨next,store first l cur.first,[]⟩
  | k+1, l, cur =>
    let left := existing f first l
    let next := pushSlots K tag f first top k (l+1) (combine K tag l left cur)
    {next with work := ⟨l,left,cur⟩ :: next.work}

theorem pushProjection (K tag f first h l n cur) :
    pushSlots K tag f first (l+h) (carries h n) l cur = carry K tag f first h l n cur := by
  induction h generalizing l n cur with
  | zero => simp [carries,pushSlots,carry]
  | succ h ih =>
    rw [carries,carry]
    split
    · simp [pushSlots]
    · rw [pushSlots,show l+(h+1) = l+1+h by omega,ih]

-- Actual fold tests bits of the original count at each absolute level.
def foldSlots (K : Hash) (tag : List Nat) (f : Front) (first : Offsets) (q n : Nat) :
    Nat → Nat → Node → Readout
  | 0, _, cur => ⟨cur.hash,[]⟩
  | h+1, l, cur =>
    let w : Write := if fromLeft n l then ⟨l,existing f first l,cur⟩
      else ⟨l,cur,⟨zero K tag l,q⟩⟩
    let next := foldSlots K tag f first q n h (l+1) (combine K tag l w.left w.right)
    {next with work := w :: next.work}

theorem foldProjection (K tag f first q n h l cur) :
    foldSlots K tag f first q n h l cur = climbPlan K tag f first q h l (n / 2^l) cur := by
  induction h generalizing l cur with
  | zero => rfl
  | succ h ih =>
    rw [foldSlots,climbPlan]
    simp only [fromLeft,Nat.shiftRight_eq_div_pow,Nat.and_one_is_mod,decide_eq_true_eq,
      ih,Nat.pow_succ,Nat.div_div_eq_div_mul]

theorem finishProjection (K tag f first q n) :
    (if full n then (⟨f.finalRoot,[]⟩ : Readout)
     else foldSlots K tag f first q n depth 0 ⟨zero K tag 0,q⟩) =
    finish K tag f first q depth n := by
  simp [full,capacity,foldProjection,finish]

end Ghost.StreamPaths

#print axioms Ghost.StreamPaths.pushProjection
#print axioms Ghost.StreamPaths.foldProjection
#print axioms Ghost.StreamPaths.finishProjection
