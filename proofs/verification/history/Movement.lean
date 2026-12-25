import Revert

namespace Ghost.History

-- Each flag denotes a successful read and positive result. The head flag
-- also requires a present, decodable value.
structure Checks where
  head : Bool := true
  tagged : Bool := true
  marked : Bool := true
  layout : Bool := true
  deriving DecidableEq, Repr

def Checks.ready (c : Checks) : Bool := c.head && c.tagged && c.marked && c.layout

inductive Route where
  | same
  | grow
  | move (fork : Nat)
  | rebuild
  | stop
  deriving DecidableEq, Repr

-- A stale preflight or cursor search enters the single rebuild attempt.
-- A failed incoming search returns before either branch is changed.
def route (x y : Branch) (a b : Nat) (c : Checks) (read : Block → Bool) : Route :=
  if !c.ready then .rebuild
  else if block x a = block y b then .same
  else if fastLink a b (y (backHeight b)) (x a) then
    if read (block x a) then .grow else .rebuild
  else
    match ancestor x y read a b with
    | .found f => .move f
    | .stale => .rebuild
    | .incoming | .limit => .stop

def removed (x : Branch) (a : Nat) : Route → List Block
  | .move f => revertHeads x f a
  | _ => []

def base (x : Branch) (a : Nat) : Route → Option (List Block)
  | .rebuild => some []
  | .move f => rewind (branch x (a+1)) (revertHeads x f a)
  | _ => some (branch x (a+1))

-- The cut counts retained rows. b + 1 means there is no apply call.
def cut (b : Nat) : Route → Nat
  | .same | .stop => b + 1
  | .grow => b
  | .move f => if atTarget f b then b + 1 else afterFork f
  | .rebuild => 0

def incoming (y : Branch) (b : Nat) (r : Route) :=
  let first := cut b r
  if first ≤ b then visit y first (b - first) else []

def completed (x y : Branch) (a b : Nat) (r : Route) :=
  (base x a r).map (· ++ incoming y b r)

theorem staleFirst (x y : Branch) (a b : Nat) (c : Checks) (read : Block → Bool)
    (bad : c.head = false ∨ c.tagged = false ∨ c.marked = false ∨ c.layout = false) :
    route x y a b c read = .rebuild := by
  rcases bad with h | h | h | h <;> simp [route, Checks.ready, h]

theorem idempotent (x : Branch) (a : Nat) (read : Block → Bool) :
    let r := route x x a a {} read
    r = .same ∧ removed x a r = [] ∧ incoming x a r = [] ∧
    completed x x a a r = some (branch x (a + 1)) := by
  simp [route, Checks.ready, removed, completed, base, incoming, cut, Nat.not_succ_le_self]

theorem normalGrowth (x y : Branch) (a : Nat) (read : Block → Bool)
    (linked : y a = x a) (present : read (block x a) = true) :
    let r := route x y a (a + 1) {} read
    r = .grow ∧ removed x a r = [] ∧ incoming y (a + 1) r = [block y (a + 1)] := by
  have e : route x y a (a+1) {} read = .grow := by
    have ne : block x a ≠ block y (a+1) := by simp [block]
    simp [route, Checks.ready, fastLink, backHeight, linked, present, ne]
  dsimp only
  rw [e]
  simp [removed, incoming, cut, visit, Ghost.Quota.historyWalk]

theorem oldLinkRequired (x y : Branch) (a : Nat) (read : Block → Bool)
    (linked : y a = x a) (gap : read (block x a) = false) :
    route x y a (a + 1) {} read = .rebuild := by
  have ne : block x a ≠ block y (a+1) := by simp [block]
  simp [route, Checks.ready, fastLink, backHeight, linked, gap, ne]

theorem stoppedBeforeWrites (x y : Branch) (a b : Nat) :
    removed x a .stop = [] ∧ incoming y b .stop = [] ∧
    completed x y a b .stop = some (branch x (a + 1)) := by
  simp [removed, incoming, cut, completed, base, Nat.not_succ_le_self]

theorem incomingDoesNotReset (x y : Branch) (a b : Nat) (read : Block → Bool)
    (missing : ancestor x y read a b = .incoming)
    (different : block x a ≠ block y b)
    (slow : fastLink a b (y (backHeight b)) (x a) = false) :
    route x y a b {} read = .stop := by
  simp [route, Checks.ready, different, slow, missing]

theorem forkCut (f b : Nat) (before : f ≤ b) :
    cut b (.move f) = f + 1 ∧ (f ≠ b → afterFork f ≤ b) := by
  unfold cut atTarget afterFork
  simp only [decide_eq_true_eq]
  split <;> omega

-- Header consistency and the cursor search determine the reusable prefix.
theorem chosenBase {x y : Branch} {a b : Nat} {parent : Block → Nat}
    (left : Linked parent x a) (right : Linked parent y b)
    (c : Checks) (read : Block → Bool) (r : Route)
    (chosen : route x y a b c read = r) (progress : r ≠ .stop) :
    cut b r ≤ b + 1 ∧ base x a r = some (branch y (cut b r)) := by
  have fresh : cut b .rebuild ≤ b + 1 ∧
      base x a .rebuild = some (branch y (cut b .rebuild)) := ⟨Nat.zero_le _, rfl⟩
  subst r
  unfold route at *
  split
  · exact fresh
  split
  next eq =>
    have e : a = b := congrArg Block.number eq
    subst b
    have same : Shared x y a a a := ⟨Nat.le_refl _, Nat.le_refl _, congrArg Block.hash eq⟩
    exact ⟨Nat.le_refl _, congrArg some (commonRows left right same)⟩
  split
  next fast =>
    split
    · simp only [fastLink, backHeight, decide_eq_true_eq] at fast
      obtain ⟨⟨gt, ha⟩, labels⟩ := fast
      have eq : b = a + 1 := by omega
      have same : Shared x y a b a := ⟨Nat.le_refl _, by omega, by rw [← ha] at labels; exact labels.symm⟩
      subst b
      exact ⟨Nat.le_succ _, congrArg some (commonRows left right same)⟩
    · exact fresh
  next =>
    have ok := ancestorVerdict x y read a b
    cases e : ancestor x y read a b <;> rw [e] at ok
    · obtain ⟨⟨shared, _⟩, _⟩ := ok
      have cutEq := (forkCut _ _ shared.2.1).1
      dsimp only
      rw [cutEq, base, atFork _ _ _ shared.1, commonRows left right shared]
      exact ⟨by have := shared.2.1; omega, rfl⟩
    · exact fresh
    · simp_all
    · exact False.elim ok

theorem appendRange (y : Branch) (b : Nat) (r : Route)
    (word : b < 2^64) (bounded : cut b r ≤ b + 1) :
    branch y (cut b r) ++ incoming y b r = branch y (b+1) := by
  unfold incoming
  dsimp only
  split
  next applyRange =>
    rw [(walkAppends _ _ _ (by omega)).1, show cut b r + (b - cut b r) = b by omega]
  next beyond =>
    rw [show cut b r = b + 1 by omega, List.append_nil]

theorem rebuild (x y : Branch) (a b : Nat) (word : b < 2^64) :
    completed x y a b .rebuild = some (branch y (b+1)) := by
  exact congrArg some (appendRange y b .rebuild word (Nat.zero_le _))

-- This conclusion requires successful reverts, reset if selected, and all
-- apply calls. It concerns the logical branch. Stale raw keys may remain.
theorem matchesRebuild {x y : Branch} {a b : Nat} {parent : Block → Nat}
    (left : Linked parent x a) (right : Linked parent y b) (word : b < 2^64)
    (c : Checks) (read : Block → Bool) (r : Route)
    (chosen : route x y a b c read = r) (progress : r ≠ .stop) :
    completed x y a b r = completed x y a b .rebuild := by
  obtain ⟨bound, initial⟩ := chosenBase left right c read r chosen progress
  rw [rebuild _ _ _ _ word, completed, initial, Option.map_some]
  exact congrArg some (appendRange y b r word bound)

end Ghost.History

#print axioms Ghost.History.staleFirst
#print axioms Ghost.History.idempotent
#print axioms Ghost.History.normalGrowth
#print axioms Ghost.History.oldLinkRequired
#print axioms Ghost.History.stoppedBeforeWrites
#print axioms Ghost.History.incomingDoesNotReset
#print axioms Ghost.History.forkCut
#print axioms Ghost.History.chosenBase
#print axioms Ghost.History.appendRange
#print axioms Ghost.History.rebuild
#print axioms Ghost.History.matchesRebuild
