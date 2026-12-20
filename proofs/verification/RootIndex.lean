import RootStep

/- One query fixes the tree kind and the root bytes. Each Boolean says
   whether that pair occurs in this header. Lists run from oldest to
   newest. The common part includes the fork and always contains genesis.
   The including block is outside both paths. -/
namespace Ghost.Root

def first (start : Nat) : List Bool → Option Nat
  | [] => none
  | b :: rest => if b then some start else first (start+1) rest

def hits (path : List Bool) := (first 0 path).isSome

theorem firstHit (xs : List Bool) (s : Nat) :
    (first s xs).isSome = true ↔ true ∈ xs := by
  induction xs generalizing s with
  | nil => simp [first]
  | cons b xs ih => cases b <;> simp [first, ih]

theorem locate {xs : List Bool} {s n} (h : first s xs = some n) :
    s ≤ n ∧ n < s + xs.length ∧ xs[n-s]? = some true ∧
    ∀ j < n-s, xs[j]? ≠ some true := by
  induction xs generalizing s with
  | nil => contradiction
  | cons b xs ih =>
    cases b with
    | true =>
      simp only [first, if_true, Option.some.injEq] at h
      subst n
      simp
    | false =>
      have rest : first (s+1) xs = some n := h
      obtain ⟨lo,hi,atN,before⟩ := ih rest
      refine ⟨by omega, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · rw [show n-s = n-(s+1)+1 by omega]
        exact atN
      · intro j bound
        cases j with
        | zero => simp
        | succ k => exact before k (by omega)

theorem firstAppend (xs ys : List Bool) (s : Nat) :
    first s (xs ++ ys) =
      match first s xs with
      | some n => some n
      | none => first (s + xs.length) ys := by
  induction xs generalizing s with
  | nil => simp [first]
  | cons b xs ih =>
    cases b <;> simp [first,ih, Nat.add_assoc, Nat.add_comm 1]

-- The node visits the new suffix from the tip down, overwriting its
-- candidate for each occurrence. The lowest matching height survives.
def collect (start : Nat) : List Bool → Option Nat
  | [] => none
  | b :: rest =>
    let higher := collect (start+1) rest
    if b then some start else higher

theorem lowest (xs : List Bool) (start : Nat) : collect start xs = first start xs := by
  induction xs generalizing start with
  | nil => rfl
  | cons b rest ih => simp only [collect,first,ih]

-- Disconnecting reads the old index before any deletes have been
-- written. A missing entry or a first height above the occurrence is
-- stale. Remove only an entry whose first occurrence is leaving.
def readyDrop (prior : Option Nat) (s : Nat) : List Bool → Prop
  | [] => True
  | b :: bs => (b = true → ∃ n, prior = some n ∧ n ≤ s) ∧ readyDrop prior (s+1) bs

def removed (prior : Option Nat) (s : Nat) : List Bool → Bool
  | [] => false
  | b :: bs => removed prior (s+1) bs || (b && removeAt prior s)

theorem keepEarlier {n s : Nat} (h : n < s) (xs : List Bool) :
    readyDrop (some n) s xs ∧ removed (some n) s xs = false := by
  induction xs generalizing s with
  | nil => exact ⟨trivial,rfl⟩
  | cons b xs ih =>
    obtain ⟨valid,keep⟩ := ih (s := s+1) (by omega)
    refine ⟨⟨fun _ => ⟨n,rfl,by omega⟩,valid⟩,?_⟩
    simp [removed,keep,removeAt,Nat.ne_of_lt h]

theorem dropFirst (xs : List Bool) (s : Nat) :
    readyDrop (first s xs) s xs ∧
      removed (first s xs) s xs = (first s xs).isSome := by
  induction xs generalizing s with
  | nil => exact ⟨trivial,rfl⟩
  | cons b xs ih =>
    cases b
    · simpa [readyDrop,removed,first] using ih (s+1)
    · obtain ⟨valid,_⟩ := keepEarlier (n := s) (s := s+1) (by omega) xs
      refine ⟨⟨fun _ => ⟨s,rfl,by omega⟩,valid⟩,?_⟩
      simp [removed,first,removeAt]

def move (stem old incoming : List Bool) (stored : Option Nat) :=
  patch (stem.length-1) stored (removed stored stem.length old) (collect stem.length incoming)

theorem moveIsRebuild (stem old incoming : List Bool) :
    let prior := first 0 (stem ++ old)
    readyDrop prior stem.length old ∧
    move stem old incoming prior = some (first 0 (stem ++ incoming)) := by
  dsimp only [move]
  rw [firstAppend,firstAppend,lowest,Nat.zero_add]
  cases h : first 0 stem with
  | none =>
    obtain ⟨valid,deleted⟩ := dropFirst old stem.length
    refine ⟨valid,?_⟩
    cases left : first stem.length old <;> cases right : first stem.length incoming <;>
      simp [patch, left] at deleted ⊢ <;> simp [deleted]
  | some n =>
    have early : n < stem.length := by simpa using (locate h).2.1
    obtain ⟨valid,kept⟩ := keepEarlier early old
    refine ⟨valid,?_⟩
    have before : n ≤ stem.length-1 := by omega
    cases added : first stem.length incoming <;> simp [patch, kept, before]

theorem rebuild (path : List Bool) : collect 0 path = first 0 path := lowest path 0

theorem atFork :
    lookup false (some 7) 7 true true true true = .accept ∧
    lookup false (some 8) 7 true true true true = .absent ∧
    lookup true (some 8) 7 true true true true = .accept := by decide +kernel

-- The same query works on a canonical parent and on a competing side
-- branch. The indexed tip may extend past the common history.
theorem probePrefix (stem rest : List Bool) (base : 0 < stem.length) :
    probe false (first 0 (stem ++ rest)) (stem.length-1) = hits stem := by
  rw [firstAppend, Nat.zero_add]
  unfold hits
  cases prior : first 0 stem with
  | some n =>
    have early := (locate prior).2.1
    have within : n ≤ stem.length-1 := by omega
    simp [probe,within]
  | none =>
    cases now : first stem.length rest with
    | none => rfl
    | some n =>
      have late := (locate now).1
      have after : ¬ n ≤ stem.length-1 := by omega
      simp [probe,after]

theorem hitsAppend (xs ys : List Bool) :
    hits (xs++ys) = (hits xs || hits ys) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hits,firstHit,List.mem_append,Bool.or_eq_true]

theorem answer (stem indexed side : List Bool) (base : 0 < stem.length) :
    lookup (hits side) (first 0 (stem++indexed)) (stem.length-1) true true true true =
      if hits (stem++side) then .accept else .absent := by
  rw [hitsAppend]
  cases seen : hits side
  · simp [lookup, probePrefix stem indexed base]
  · simp [lookup]

theorem eligible (stem indexed side : List Bool) (base : 0 < stem.length) :
    lookup (hits side) (first 0 (stem++indexed)) (stem.length-1) true true true true =
      .accept ↔ true ∈ stem ++ side := by
  rw [answer stem indexed side base]
  split
  next yes => exact iff_of_true rfl ((firstHit _ _).mp yes)
  next no => exact iff_of_false (by decide) (fun h => no ((firstHit _ _).mpr h))

theorem orphanExcluded (stem indexed side : List Bool) (base : 0 < stem.length)
    (notEarlier : true ∉ stem) (notOnSide : true ∉ side) :
    lookup (hits side) (first 0 (stem++indexed)) (stem.length-1) true true true true =
      .absent := by
  rw [answer stem indexed side base,if_neg]
  intro h
  have bad := (firstHit _ _).mp h
  exact (List.mem_append.mp bad).elim notEarlier notOnSide

-- The node checks the actual header behind a positive index hit.
-- The exact first-height invariant gives the expected value there.
theorem backedByHeader {stem rest : List Bool} {height : Nat}
    (nonempty : 0 < stem.length)
    (hit : first 0 (stem ++ rest) = some height) (early : height ≤ stem.length-1) :
    stem[height]? = some true := by
  have ok := (locate hit).2.2.1
  rw [Nat.sub_zero, List.getElem?_append_left (by omega)] at ok
  exact ok

theorem stillChecksOnSide (stem indexed side : List Bool)
    (base : 0 < stem.length) (steady : Bool) :
    nodeDecision (hits (stem++side))
      (lookup (hits side) (first 0 (stem++indexed)) (stem.length-1) true true true steady) =
      hits (stem++side) := by
  cases steady
  · simp [lookup,nodeDecision]
  · rw [answer _ _ _ base]
    cases hits (stem++side) <;> rfl

theorem movingView (side : Bool) (entry : Option Nat) (fork : Nat) :
    lookup side entry fork true true true false = .unavailable := by
  simp [lookup]

theorem mismatchedEntry (entry : Option Nat) (fork : Nat)
    (needed : probe false entry fork = true) (walk stable : Bool) :
    nodeDecision walk (lookup false entry fork true true false stable) = false := by
  simp [lookup,needed,nodeDecision]

theorem faultRefused (side walk : Bool) (entry : Option Nat) (fork : Nat) :
    nodeDecision walk (lookup side entry fork true false true true) = false := by
  simp [lookup,nodeDecision]

-- A missing or behind index is the existing fallback, not a constant
-- cost operation. The header walk is allowed to check the whole ancestry.
def walk : List Bool → Bool
  | [] => false
  | b :: rest => b || walk rest

theorem walkOK (xs : List Bool) : walk xs.reverse = hits xs := by
  suffices any : ∀ ys, walk ys = true ↔ true ∈ ys by
    apply Bool.eq_iff_iff.mpr
    rw [any,List.mem_reverse, hits,firstHit]
  intro ys
  induction ys with
  | nil => simp [walk]
  | cons b rest ih => cases b <;> simp [walk,ih]

theorem fallback (parent : List Bool) (side stable ok : Bool) (entry : Option Nat) (fork : Nat) :
    nodeDecision (walk parent.reverse) (lookup side entry fork false ok true stable) =
    hits parent := by simpa [lookup,nodeDecision] using walkOK parent

theorem lookupBounds (depth : Nat) (fetch : Bool) :
    (reads depth fetch).headers ≤ depth + 1 ∧
    (reads depth fetch).canonical ≤ depth + 5 ∧
    (reads depth fetch).heads = 2 ∧ (reads depth fetch).heights = 1 := by
  cases fetch <;> simp [reads]

theorem canonicalCost (height : Option Nat) (fork : Nat) :
    let calls := reads 0 (probe false height fork)
    calls.headers ≤ 1 ∧ calls.canonical ≤ 5 ∧ calls.heads = 2 ∧ calls.heights = 1 :=
  lookupBounds 0 _

theorem canonicalHit (height fork : Nat) (ok : height ≤ fork) :
    reads 0 (probe false (some height) fork) = ⟨1,5,2,1⟩ := by
  simp [probe,ok,reads]

end Ghost.Root
#print axioms Ghost.Root.firstHit
#print axioms Ghost.Root.locate
#print axioms Ghost.Root.firstAppend
#print axioms Ghost.Root.lowest
#print axioms Ghost.Root.keepEarlier
#print axioms Ghost.Root.dropFirst
#print axioms Ghost.Root.moveIsRebuild
#print axioms Ghost.Root.rebuild
#print axioms Ghost.Root.probePrefix
#print axioms Ghost.Root.hitsAppend
#print axioms Ghost.Root.answer
#print axioms Ghost.Root.eligible
#print axioms Ghost.Root.orphanExcluded
#print axioms Ghost.Root.backedByHeader
#print axioms Ghost.Root.stillChecksOnSide
#print axioms Ghost.Root.movingView
#print axioms Ghost.Root.mismatchedEntry
#print axioms Ghost.Root.faultRefused
#print axioms Ghost.Root.walkOK
#print axioms Ghost.Root.fallback
#print axioms Ghost.Root.lookupBounds
#print axioms Ghost.Root.canonicalCost
#print axioms Ghost.Root.canonicalHit
#print axioms Ghost.Root.atFork
