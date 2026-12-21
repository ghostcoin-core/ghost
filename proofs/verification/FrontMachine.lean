import FrontBoundary

namespace Ghost.Opening.Frontier

-- Mirror the two loops which inspect bit l of the original count.
-- A carry out of the top level stores the completed root.
def pushLoop (K : Hash) (tag : List Nat) (f : Front) (n : Nat) :
    Nat → Nat → Digest → Front
  | 0, _, v => {f with finalRoot := v}
  | d+1, i, v =>
    if ((n >>> i) &&& 1) = 0 then {f with slots := patch f.slots i v}
    else pushLoop K tag f n d (i+1) (join K tag i (f.slots i) v)

def rootLoop (K : Hash) (tag : List Nat) (f : Front) (n : Nat) :
    Nat → Nat → Digest → Digest
  | 0, _, v => v
  | d+1, i, v =>
    let next := if ((n >>> i) &&& 1) = 1 then join K tag i (f.slots i) v
      else join K tag i v (zero K tag i)
    rootLoop K tag f n d (i+1) next

theorem pushLoopMatches (K tag f n d i v) :
    pushLoop K tag f n d i v = append K tag f d i (n / 2^i) v := by
  induction d generalizing i v with
  | zero => rfl
  | succ d ih =>
    rw [pushLoop,append,Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow]
    split
    · rfl
    · rw [ih,Nat.div_div_eq_div_mul,Nat.pow_succ]

theorem rootLoopMatches (K tag f n d i v) :
    rootLoop K tag f n d i v = climb K tag f d i (n / 2^i) v := by
  induction d generalizing i v with
  | zero => rfl
  | succ d ih =>
    rw [rootLoop,climb,Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow]
    simp only [ih,Nat.div_div_eq_div_mul,Nat.pow_succ]

-- Count the parent hashes computed before the append loop stops.
def carries : Nat → Nat → Nat
  | 0, _ => 0
  | h+1, n => if n % 2 = 0 then 0 else carries h (n/2) + 1

theorem atMostDepth (h n) : carries h n ≤ h := by
  induction h generalizing n with
  | zero => exact Nat.le_refl 0
  | succ h ih =>
    rw [carries]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

theorem exitsFull {h n} (room : n < 2^h) : carries h n = h ↔ n+1 = 2^h := by
  induction h generalizing n with
  | zero =>
    have small : n < 1 := room
    have eq : n = 0 := by omega
    subst n
    decide
  | succ h ih =>
    rw [Nat.pow_succ] at room ⊢
    rw [carries]
    split
    · omega
    next odd =>
      rw [Nat.succ.injEq, ih (by omega)]
      omega

-- Two loads for the next global position and the append. Metadata takes
-- four reads per load. This deliberately excludes optional lookup indices,
-- the block-start record, journaling and proof construction.
def frontierReads (h n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => frontierReads h n i + (if selected h n i then 1 else 0)

theorem readsBound (h n i) : frontierReads h n i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [frontierReads]
    split <;> omega

theorem fixedDepth (n : Nat) : carries nodeDepth n ≤ 32 ∧
    2 * (4 + frontierReads nodeDepth n nodeDepth) ≤ 72 := by
  have bound := readsBound nodeDepth n nodeDepth
  unfold nodeDepth at bound ⊢
  exact ⟨atMostDepth ..,by omega⟩

end Ghost.Opening.Frontier

#print axioms Ghost.Opening.Frontier.pushLoopMatches
#print axioms Ghost.Opening.Frontier.rootLoopMatches
#print axioms Ghost.Opening.Frontier.atMostDepth
#print axioms Ghost.Opening.Frontier.exitsFull
#print axioms Ghost.Opening.Frontier.readsBound
#print axioms Ghost.Opening.Frontier.fixedDepth
