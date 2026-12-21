import FrontRoot

namespace Ghost.Opening
namespace Frontier

def side (i l : Nat) := decide (i / 2^l % 2 = 1)

theorem lowBit (i l : Nat) : side i l = decide (((i >>> l) &&& 1) = 1) := by
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow]
  rfl

def adjacent (i : Nat) := if i % 2 = 1 then i-1 else i+1

def proof (K : Hash) (tag : List Nat) (a : Layer) (i : Nat) : Path where
  right := side i
  sibling h := digestList (levels K tag 0 a h (adjacent (i/2^h)))

theorem pathPosition (K tag a i h) : (proof K tag a i).pos h = i % 2^h := by
  induction h with
  | zero => rw [Path.pos,Nat.pow_zero,Nat.mod_one]
  | succ h ih =>
    rw [Path.pos,ih,Nat.pow_succ,Nat.mod_mul]
    change i % 2^h + (if side i h then 2^h else 0) = _
    by_cases bit : i / 2^h % 2 = 1
    · simp [side,bit]
    · have clear : i / 2^h % 2 = 0 := by omega
      simp [side,clear]

theorem shortProof (K tag a i h) : Sized (proof K tag a i) h := by
  intro l _
  simp only [proof,digestList,vector,List.length_ofFn]

theorem folded (K tag a i h) :
    (proof K tag a i).fold K tag (a i) h = levels K tag 0 a h (i/2^h) := by
  induction h with
  | zero => simp [Path.fold,levels]
  | succ h ih =>
    rw [Path.fold,ih,Nat.pow_succ,← Nat.div_div_eq_div_mul]
    conv => rhs; rw [levels,pairs]
    simp only [proof,nodeMessage,side,adjacent,decide_eq_true_eq,Nat.zero_add,join]
    by_cases bit : i / 2^h % 2 = 1
    · rw [if_pos bit,if_pos bit,show 2*(i/2^h/2)+1 = i/2^h by omega,
        show 2*(i/2^h/2) = i/2^h-1 by omega]
    · rw [if_neg bit,if_neg bit,show 2*(i/2^h/2) = i/2^h by omega]

variable {K : Hash} {tag : List Nat} {h i n : Nat} {a : Layer} {f : Front}

theorem authenticated (s : Correct K tag h n f a) (index : i < 2^h) :
    (proof K tag a i).pos h = i ∧
    (proof K tag a i).fold K tag (a i) h = root K tag f h n := by
  constructor
  · rw [pathPosition,Nat.mod_eq_of_lt index]
  · rw [folded,Nat.div_eq_of_lt index,readRoot s]

-- Given a representation of the retained tree, the opening proof and
-- its position identify the actual leaf at that position.
theorem atPosition {x p}
    (s : Correct K tag h n f a) (index : i < 2^h)
    (pos : Path.pos p h = i) (sizes : Sized p h)
    (same : p.fold K tag x h = root K tag f h n)
    (binding : PathBinding K tag h p (proof K tag a i) x (a i)) :
    x = a i := by
  have witness := authenticated s index
  exact equalLeaf sizes (shortProof _ _ _ _ _) binding
    (pos.trans witness.1.symm) (same.trans witness.2.symm)

end Frontier

end Ghost.Opening
#print axioms Ghost.Opening.Frontier.lowBit
#print axioms Ghost.Opening.Frontier.pathPosition
#print axioms Ghost.Opening.Frontier.shortProof
#print axioms Ghost.Opening.Frontier.folded
#print axioms Ghost.Opening.Frontier.authenticated
#print axioms Ghost.Opening.Frontier.atPosition
