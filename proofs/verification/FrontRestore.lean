import FrontMachine

namespace Ghost.Opening.Frontier

variable {K : Hash} {tag : List Nat} {h l n : Nat} {a : Layer} {f : Front}

/-- At a set bit, the sibling on the path to position n is the completed
left subtree needed by the frontier immediately before that insertion. -/
def LeftPath (K : Hash) (tag : List Nat) (f : Front) (h l n : Nat) (a : Layer) :=
  ∀ j < h, (n / 2^j) % 2 = 1 →
    f.slots (l+j) = levels K tag l a j (adjacent (n / 2^j))

theorem beforeLast (room : n < 2^h) (path : LeftPath K tag f h l n a) :
    Represents K tag f h l n a := by
  induction h generalizing n l a with
  | zero => simp only [Nat.pow_zero] at room; exact fun e => by omega
  | succ h ih =>
    rw [Nat.pow_succ] at room
    rw [Represents]
    constructor
    · intro odd
      have slot := path 0 (by omega)
      simpa [levels, adjacent, odd] using slot
    · apply ih (by omega)
      intro j hj bit
      have up := path (j+1) (by omega)
      rw [compress, Nat.pow_succ', ← Nat.div_div_eq_div_mul, show l+(j+1) = l+1+j by omega] at up
      exact up bit

theorem siblingsSupplyLeft (path : ∀ j < h,
    digestList (f.slots j) = (proof K tag a n).sibling j) :
    LeftPath K tag f h 0 n a := by
  intro j hj _
  rw [Nat.zero_add]
  exact digestEq (path j hj)

-- Restore a nonempty snapshot from its final record, without the preceding page.
def seed (K : Hash) (tag : List Nat) (f : Front) (h n : Nat) (v : Digest) :=
  pushLoop K tag f n h 0 v

theorem restoreSnapshot (room : n < 2^h) (path : LeftPath K tag f h 0 n a)
    (padded : Padded K tag 0 (n+1) a) :
    Correct K tag h (n+1) (seed K tag f h n (a n)) a := by
  have step := modelStep (beforeLast room path) room (a n)
  have id : patch a n (a n) = a := by
    funext i
    by_cases hit : i = n <;> simp [patch, hit]
  rw [id] at step
  simp only [seed, pushLoopMatches, Nat.pow_zero, Nat.div_one]
  exact ⟨room, step, padded⟩

def restoreRoot (K : Hash) (tag : List Nat) (f : Front) (h n : Nat) :=
  if n = 2^h then f.finalRoot else rootLoop K tag f n h 0 (zero K tag 0)

theorem restoredRoot (ok : Correct K tag h n f a) :
    restoreRoot K tag f h n = levels K tag 0 a h 0 := by
  simpa only [root, restoreRoot, rootLoopMatches, Nat.pow_zero, Nat.div_one] using readRoot ok

-- Independent reference writes at consecutive positions in the entire layer.
def install (a : Layer) (n : Nat) : List Digest → Layer
  | [] => a
  | v :: vs => install (patch a n v) (n+1) vs

def replay (K : Hash) (tag : List Nat) (h : Nat) (f : Front) (n : Nat) : List Digest → Front
  | [] => f
  | v :: vs => replay K tag h (pushLoop K tag f n h 0 v) (n+1) vs

theorem replayCorrect (ok : Correct K tag h n f a) (vs : List Digest) (fits : n + vs.length ≤ 2^h) :
    Correct K tag h (n + vs.length) (replay K tag h f n vs) (install a n vs) := by
  induction vs generalizing n a f with
  | nil => exact ok
  | cons v vs ih =>
    rw [List.length_cons] at fits ⊢
    rw [replay, install, pushLoopMatches, Nat.pow_zero, Nat.div_one,
        show n + (vs.length + 1) = n+1 + vs.length by omega]
    exact ih (extended ok (by omega) v) (by omega)

theorem replayFromLast (path : LeftPath K tag f h 0 n a)
    (padded : Padded K tag 0 (n+1) a) (vs : List Digest) (fits : n+1 + vs.length ≤ 2^h) :
    restoreRoot K tag (replay K tag h (seed K tag f h n (a n)) (n+1) vs) h (n+1 + vs.length) =
      levels K tag 0 (install a (n+1) vs) h 0 :=
  restoredRoot (replayCorrect (restoreSnapshot (by omega) path padded) vs fits)

theorem replayFromEmpty (vs : List Digest) (fits : vs.length ≤ 2^h) :
    restoreRoot K tag (replay K tag h blank 0 vs) h vs.length =
      levels K tag 0 (install (fun _ => zero K tag 0) 0 vs) h 0 := by
  have init : Correct K tag h 0 blank (fun _ => zero K tag 0) :=
    ⟨Nat.zero_le _, start .., fun _ _ => rfl⟩
  simpa using restoredRoot (replayCorrect init vs (by omega))

end Ghost.Opening.Frontier

#print axioms Ghost.Opening.Frontier.beforeLast
#print axioms Ghost.Opening.Frontier.siblingsSupplyLeft
#print axioms Ghost.Opening.Frontier.restoreSnapshot
#print axioms Ghost.Opening.Frontier.restoredRoot
#print axioms Ghost.Opening.Frontier.replayCorrect
#print axioms Ghost.Opening.Frontier.replayFromLast
#print axioms Ghost.Opening.Frontier.replayFromEmpty
