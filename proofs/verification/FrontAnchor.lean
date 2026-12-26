import FrontRestore

namespace Ghost.Opening.Frontier

variable {K : Hash} {tag : List Nat} {h l n : Nat} {a : Layer} {f g : Front}

def finish (K : Hash) (tag : List Nat) (f : Front) (h l n : Nat) :=
  if n = 2^h then f.finalRoot else climb K tag f h l n (zero K tag l)

/-- On a carry, the low bit clears. Reading the result skips that bit
by combining two empty subtrees, including at the full-tree boundary. -/
theorem finishEven (K tag f h l q) :
    finish K tag f (h+1) l (q*2) = finish K tag f h (l+1) q := by
  simp only [finish, Nat.pow_succ, Nat.mul_left_inj (by decide : (2:Nat) ≠ 0)]
  split
  · rfl
  · rw [climb, Nat.mul_mod_left, if_neg (by decide : 0 ≠ (1:Nat)),
        Nat.mul_div_cancel _ (by decide : 0 < 2), zero]

theorem carryReadback (K tag f l) (room : n < 2^h) (v : Digest) :
    finish K tag (append K tag f h l n v) h l (n+1) = climb K tag f h l n v := by
  induction h generalizing n l v with
  | zero =>
    have e : n = 0 := by omega
    simp [finish, e, append, climb]
  | succ h ih =>
    rw [Nat.pow_succ] at room
    rw [append]
    split
    next even =>
      have ne : n+1 ≠ 2^(h+1) := by rw [Nat.pow_succ]; omega
      rw [finish, if_neg ne, climb, climb]
      simp only [if_pos (show (n+1)%2 = 1 by omega), if_neg (show n%2 ≠ 1 by omega),
        patch, ite_true, show (n+1)/2 = n/2 by omega]
      apply Live.climbs
      intro j _
      simp [patch, show l+1+j ≠ l by omega]
    next odd =>
      rw [show n+1 = (n/2+1)*2 by omega, finishEven, ih _ (by omega), climb,
        if_pos (show n%2 = 1 by omega)]

-- A checked right sibling on the last-leaf path is the empty subtree.
def endPath (K : Hash) (tag : List Nat) (f : Front) (n : Nat) : Path where
  right := side n
  sibling j := digestList (if side n j then f.slots j else zero K tag j)

theorem endFold (K tag f n v h) :
    climb K tag f h 0 n v = (endPath K tag f n).fold K tag v h := by
  let p := endPath K tag f n
  have go (d i : Nat) : climb K tag f d i (n / 2^i) (p.fold K tag v i) =
      p.fold K tag v (i+d) := by
    induction d generalizing i with
    | zero => rfl
    | succ d ih =>
      rw [show i+(d+1) = i+1+d by omega, ← ih (i+1), climb, Path.fold]
      simp only [Nat.div_div_eq_div_mul, Nat.pow_succ, p, endPath, side, nodeMessage,
        decide_eq_true_eq, join]
      split <;> rfl
  simpa [p, Path.fold] using go h 0

theorem seedReadback (room : n < 2^h) (v : Digest) :
    restoreRoot K tag (seed K tag f h n v) h (n+1) =
      (endPath K tag f n).fold K tag v h := by
  simp only [restoreRoot, sharedFold, root, seed, pushLoopMatches, Nat.pow_zero, Nat.div_one]
  exact (carryReadback K tag f 0 room v).trans (endFold K tag f n v h)

-- The path-binding premise is local to the two paths, just as in equalLeaf.
theorem equalSiblings {p q : Path} {x y : Digest} (sizes : Sized p h) (other : Sized q h)
    (binding : PathBinding K tag h p q x y) (pos : p.pos h = q.pos h)
    (same : p.fold K tag x h = q.fold K tag y h) :
    ∀ i < h, p.sibling i = q.sibling i := by
  induction h with
  | zero => intro i hi; omega
  | succ d ih =>
    obtain ⟨direction, lower⟩ := previousPosition pos
    have messages := binding d (by omega) same
    unfold Path.parentInput nodeMessage at messages
    have children := List.append_cancel_left messages
    rw [direction] at children
    have both : p.sibling d = q.sibling d ∧
        p.fold K tag x d = q.fold K tag y d := by
      split at children
      · have len := (sizes d (by omega)).trans (other d (by omega)).symm
        exact ⟨List.append_inj_left children len, digestEq (List.append_inj_right children len)⟩
      · have len : (digestList (p.fold K tag x d)).length =
            (digestList (q.fold K tag y d)).length := by simp [digestList, vector]
        exact ⟨List.append_inj_right children len, digestEq (List.append_inj_left children len)⟩
    intro i hi
    by_cases last : i = d
    · exact last.symm ▸ both.1
    · exact ih (fun j hj => sizes j (by omega)) (fun j hj => other j (by omega))
        (fun j hj => binding j (by omega)) lower both.2 i (by omega)

/-- A successful final-leaf readback authenticates all active slots.
This connects the observed root test to the full-layer specification. -/
theorem anchorAccepted (ok : Correct K tag h (n+1) g a) {x : Digest}
    (same : restoreRoot K tag (seed K tag f h n x) h (n+1) = root K tag g h (n+1))
    (binding : PathBinding K tag h (endPath K tag f n) (proof K tag a n) x (a n)) :
    x = a n ∧ Correct K tag h (n+1) (seed K tag f h n x) a := by
  have room : n < 2^h := ok.fits
  have sizes : Sized (endPath K tag f n) h := by
    intro i _
    simp [endPath, digestList, vector]
  have equalPos : (endPath K tag f n).pos h = (proof K tag a n).pos h := by
    suffices ∀ d, (endPath K tag f n).pos d = (proof K tag a n).pos d from this h
    intro d
    induction d with
    | zero => rfl
    | succ d ih => rw [Path.pos, Path.pos, ih]; rfl
  rw [seedReadback room] at same
  have equalRoot := same.trans (authenticated ok room).2.symm
  have value := equalLeaf sizes (shortProof K tag a n h) binding equalPos equalRoot
  have siblings := equalSiblings sizes (shortProof K tag a n h) binding equalPos equalRoot
  refine ⟨value, ?_⟩
  rw [value]
  apply restoreSnapshot room _ ok.padded
  intro i hi bit
  have e := siblings i hi
  simp only [endPath, proof, side, bit, decide_true, if_true] at e
  rw [Nat.zero_add]
  exact digestEq e

theorem verifiedReplay (ok : Correct K tag h (n+1) g a) {x : Digest}
    (same : restoreRoot K tag (seed K tag f h n x) h (n+1) = root K tag g h (n+1))
    (binding : PathBinding K tag h (endPath K tag f n) (proof K tag a n) x (a n))
    (vs : List Digest) (fits : n+1 + vs.length ≤ 2^h) :
    restoreRoot K tag (replay K tag h (seed K tag f h n x) (n+1) vs) h (n+1 + vs.length) =
      levels K tag 0 (install a (n+1) vs) h 0 :=
  restoredRoot (replayCorrect (anchorAccepted ok same binding).2 vs fits)

end Ghost.Opening.Frontier

#print axioms Ghost.Opening.Frontier.finishEven
#print axioms Ghost.Opening.Frontier.carryReadback
#print axioms Ghost.Opening.Frontier.endFold
#print axioms Ghost.Opening.Frontier.seedReadback
#print axioms Ghost.Opening.Frontier.equalSiblings
#print axioms Ghost.Opening.Frontier.anchorAccepted
#print axioms Ghost.Opening.Frontier.verifiedReplay
