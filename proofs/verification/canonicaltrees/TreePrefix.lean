import TreeFrontier

namespace Ghost.CanonicalTrees
open Ghost.Opening

-- A CoinPrefixes cursor is the edge of the first s.count borrowed leaves.
-- A bad slice or count returns None without modifying it.
def query (K : Hash) (tag : List Nat) (values : List Digest) (s : Edge) (n : Nat) :
    Option Digest × Edge :=
  if n > capacity ∨ n < s.count ∨ values.length < n then (none,s)
  else
    let next := pushAll K tag s ((values.take n).drop s.count)
    (some (readRootAt K tag next),next)

theorem rejectedQuery (K tag values s n) :
    (query K tag values s n).1 = none ↔ n > capacity ∨ n < s.count ∨ values.length < n := by
  simp [query]
  grind

theorem rejectedCursor (bad : (query K tag values s n).1 = none) :
    (query K tag values s n).2 = s := by
  rw [query,if_pos ((rejectedQuery ..).mp bad)]

theorem noRollover (K tag s vs) (small : s.count + vs.length ≤ capacity) :
    (pushAll K tag s vs).count = s.count + vs.length := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons] at small ⊢
    have ne : s.count ≠ capacity := by omega
    have advance : (push K tag s v).count = s.count + 1 := by simp [push,prepare,fill,ne]
    change (pushAll K tag (push K tag s v) vs).count = _
    rw [ih _ (by omega),advance]
    omega

def firstEdge (K tag) (values : List Digest) (n : Nat) :=
  pushAll K tag (emptyEdge 0) (values.take n)

theorem prefixCorrect (bound : n ≤ capacity) (supplied : n ≤ values.length)
    (start : s = firstEdge K tag values s.count) (forward : s.count ≤ n) :
    let next := firstEdge K tag values n
    query K tag values s n = (some (readRootAt K tag next),next) ∧ next.count = n := by
  have body : pushAll K tag s ((values.take n).drop s.count) = firstEdge K tag values n := by
    calc
      _ = pushAll K tag (firstEdge K tag values s.count) ((values.take n).drop s.count) :=
        congrArg (fun prev => pushAll K tag prev ((values.take n).drop s.count)) start
      _ = _ := by
        rw [firstEdge,firstEdge,pushAll,pushAll,pushAll,← List.foldl_append]
        have split := List.take_append_drop s.count (values.take n)
        rw [List.take_take,Nat.min_eq_left forward] at split
        rw [split]
  dsimp only
  refine ⟨by rw [query,if_neg (by omega),body],?_⟩
  have len : (values.take n).length = n := by simp [supplied]
  rw [firstEdge,noRollover _ _ _ _ (by simp [emptyEdge,len,bound]),len]
  simp [emptyEdge]

-- Each of the two requested roots uses the same overwrite-on-match fold.
-- A hit in the recent range wins over every earlier hit.
def lastMatch (hit : Nat → Bool) (indices : List Nat) :=
  indices.foldl (fun found i => if hit i then some i else found) none

theorem lastMatchReverse (hit : Nat → Bool) (indices : List Nat) :
    lastMatch hit indices = indices.reverse.find? hit := by
  suffices aux : ∀ xs : List Nat, lastMatch hit xs.reverse = xs.find? hit from by
    simpa using aux indices.reverse
  intro xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    unfold lastMatch at *
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,List.find?_cons]
    cases hit i <;> rfl

def locate (n : Nat) (hit : Nat → Bool) :=
  let cut := n - 1024
  if n > capacity then none
  else (lastMatch hit (List.range' cut (n+1-cut))).or (lastMatch hit (List.range cut))

theorem twoPass (n : Nat) (hit : Nat → Bool) :
    locate n hit = if n > capacity then none else (List.range (n+1)).reverse.find? hit := by
  unfold locate
  dsimp only
  split
  · rfl
  rw [lastMatchReverse,lastMatchReverse,← List.find?_append,← List.reverse_append]
  let cut := n-1024
  have concat : List.range cut ++ List.range' cut (n+1-cut) = List.range (n+1) := by
    rw [List.range_eq_range',List.range_eq_range']
    have both := List.range'_append (s := 0) (step := 1) (m := cut) (n := n+1-cut)
    simpa [show cut+(n+1-cut)=n+1 by unfold cut; omega] using both
  rw [concat]

theorem noPrefixMatch (n : Nat) (hit : Nat → Bool) :
    locate n hit = none ↔ n > capacity ∨ ∀ i, i ≤ n → hit i = false := by
  rw [twoPass]
  split
  next large => simp [large]
  next small => simp [small,List.find?_eq_none,Nat.lt_succ_iff]

theorem latestPrefix (found : locate n hit = some i) :
    n ≤ capacity ∧ i ≤ n ∧ hit i = true ∧ ∀ j, j ≤ n → hit j = true → j ≤ i := by
  rw [twoPass] at found
  split at found
  · contradiction
  next fits =>
    have mem := List.mem_of_find?_eq_some found
    simp only [List.mem_reverse,List.mem_range,Nat.lt_succ_iff] at mem
    refine ⟨by omega,mem,List.find?_some found,?_⟩
    intro j bound yes
    obtain ⟨_,before,after,split,miss⟩ := List.find?_eq_some_iff_append.mp found
    have sorted : (List.range (n+1)).reverse.Pairwise (· > ·) := by
      rw [List.range_eq_range']
      exact List.pairwise_reverse.mpr (List.pairwise_lt_range' 1)
    have member : j ∈ (List.range (n+1)).reverse := by simp [Nat.lt_succ_iff,bound]
    rw [split] at member sorted
    rcases List.mem_append.mp member with prior | rest
    · simpa [yes] using miss j prior
    rcases List.mem_cons.mp rest with rfl | later
    · exact Nat.le_refl _
    exact Nat.le_of_lt ((List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 j later)

#print axioms rejectedQuery
#print axioms rejectedCursor
#print axioms noRollover
#print axioms prefixCorrect
#print axioms lastMatchReverse
#print axioms twoPass
#print axioms noPrefixMatch
#print axioms latestPrefix

end Ghost.CanonicalTrees
