import ReceiptBuffer

/- Indexed values are opaque. Both constructions are parametric in the
   same hash and empty-root constant. The old traversal stores sorted
   pairs. The new traversal uses ranks, cursor runs and short paths. -/
namespace Ghost.ReceiptTrie

abbrev Paths := List Bytes
abbrev Values := Bytes → Bytes

theorem uniqueIndex {n i j} (size : n ≤ 2^64) (a : i < n) (b : j < n)
    (same : key i = key j) : i = j := by
  obtain ⟨ri, hi⟩ := rankBounds a
  obtain ⟨rj, hj⟩ := rankBounds b
  have e : key (slot n (rank n i)) = key (slot n (rank n j)) := by rw [hi, hj, same]
  by_cases lt : rank n i < rank n j
  · have h := (canonicalOrder size lt rj).noPrefix []
    simp [e] at h
  by_cases gt : rank n j < rank n i
  · have h := (canonicalOrder size gt ri).noPrefix []
    simp [e] at h
  have eq : rank n i = rank n j := by omega
  rw [eq, hj] at hi
  exact hi.symm

-- A specification of the original index attached to each full path.
-- This search is used only for the abstract value mapping.
def lookup (n : Nat) (read : Nat → Bytes) (path : Bytes) :=
  match (List.range n).find? (fun i => key i == path) with
  | none => []
  | some i => read i

theorem lookupExact {n i} (size : n ≤ 2^64) (validIndex : i < n) (read : Nat → Bytes) :
    lookup n read (key i) = read i := by
  unfold lookup
  split
  next no =>
    have h := List.find?_eq_none.mp no i (List.mem_range.mpr validIndex)
    simp at h
  next j yes =>
    have inside := List.mem_range.mp (List.mem_of_find?_eq_some yes)
    have matchKey := List.find?_some yes
    have equal := uniqueIndex size inside validIndex (beq_iff_eq.mp matchKey)
    exact congrArg read equal

def fits (paths : Paths) (fuel : Nat) := ∀ item ∈ paths, item.length < fuel

private theorem shorter {xs : Paths} {fuel : Nat} (ok : valid xs) (many : 2 ≤ xs.length)
    (bound : fits xs (fuel+1)) {paths : Paths} (sub : ∀ p ∈ paths, p ∈ xs)
    {start : Bytes} (step : start ≠ []) : fits (tails start paths) fuel := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  have a := bound x (sub x hx)
  have b := noTerminal ok.1 many _ (sub x hx)
  have c : start.length ≠ 0 := by simpa using step
  have d : x.length ≠ 0 := by simpa using b
  rw [List.length_drop]
  omega

def span (a b : Bytes) (rest : Paths) :=
  shared a ((b :: rest).getLast (by simp))

theorem spanAll {a b rest} (ok : valid (a :: b :: rest)) :
    covers (span a b rest) (a :: b :: rest) := by
  have split := List.dropLast_concat_getLast (l := b :: rest) (by simp)
  have order : (a :: ((b :: rest).dropLast ++ [(b :: rest).getLast (by simp)])).Pairwise Before :=
    by rw [split]; exact ok.1
  have h := commonInterval order
  rw [split] at h
  exact h

def pathBytes (client leaf : Bool) (path : Bytes) :=
  if client then encodePath leaf path else string (compact leaf path)

def branches (client : Bool) (paths : Paths) :=
  if client then (runs 0 16 paths).1 else groups 0 16 paths

def whereNext (group : Paths) := [current (group.headD [])]

-- A nonempty group is traversed below its selected nibble. Empty
-- children have the RLP empty string, as does the branch value.
def build (client : Bool) (hash : Digest) (read : Values) (stop : Bytes) :
    Nat → Bytes → Paths → Bytes
  | 0, _, xs => if xs = [] then [] else stop
  | _+1, _, [] => []
  | _+1, stem, [path] => packet (pathBytes client true path ++ string (read (stem ++ path)))
  | fuel+1, stem, a :: b :: rest =>
    let xs := a :: b :: rest
    let ext := span a b rest
    if ext = [] then
      let children := (branches client xs).map fun group =>
        if group = [] then [128]
        else
          let step := whereNext group
          reference hash (build client hash read stop fuel (stem ++ step) (tails step group))
      packet (children.flatten ++ [128])
    else
      let inner := build client hash read stop fuel (stem ++ ext) (tails ext xs)
      packet (pathBytes client false ext ++ reference hash inner)

private theorem nextValid {xs group} (ok : valid xs) (many : 2 ≤ xs.length)
    (g : group ∈ groups 0 16 xs) (nonempty : group ≠ []) :
    valid (tails (whereNext group) group) ∧ (∀ x ∈ group, x ∈ xs) := by
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp g
  have first : (xs.filter (matching n)).headD [] ∈ xs.filter (matching n) := by
    cases h : xs.filter (matching n) with
    | nil => contradiction
    | cons a rest => simp
  have label : whereNext (xs.filter (matching n)) = [n] :=
    congrArg (fun x => [x]) (beq_iff_eq.mp (List.mem_filter.mp first).2)
  rw [label]
  exact ⟨childValid ok many n, fun x hx => (List.mem_filter.mp hx).1⟩

-- The two distinct cutoff values are arbitrary. Thus the result of a
-- well-formed construction cannot rely on exhausting the depth bound.
theorem sameNode (hash : Digest) (read : Values) (left right : Bytes)
    {fuel : Nat} {xs : Paths} (stem : Bytes) (ok : valid xs)
    (depth : fits xs fuel) (limit : fuel ≤ 19) :
    build true hash read left fuel stem xs = build false hash read right fuel stem xs := by
  induction fuel generalizing xs stem with
  | zero =>
    cases xs with
    | nil => rfl
    | cons a rest => have h := depth a (by simp); omega
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons a ys =>
      cases ys with
      | nil =>
        have small := depth a (by simp)
        have e := compactRlp true (by omega : a.length ≤ 18) (ok.2 a (by simp))
        simp [build, pathBytes, e]
      | cons b rest =>
        have many : 2 ≤ (a :: b :: rest).length := by simp
        have bound : fuel ≤ 19 := by omega
        rw [build, build]
        dsimp only
        by_cases noSpan : span a b rest = []
        · simp only [if_pos noSpan, branches, if_true, Bool.false_eq_true, if_false,
            branchPartition ok many]
          apply congrArg packet
          apply congrArg (· ++ [128])
          apply congrArg List.flatten
          apply List.map_congr_left
          intro g hg
          by_cases empty : g = []
          · simp [empty]
          obtain ⟨next, sub⟩ := nextValid ok many hg empty
          have smaller := shorter ok many depth sub (start := whereNext g) (by simp [whereNext])
          simp only [if_neg empty, ih _ next smaller bound]
        · have all := spanAll ok
          have next := validTails ok all
          have smaller := shorter ok many depth (fun _ h => h) noSpan
          obtain ⟨suffix, eq⟩ := all a (by simp)
          have small := depth a (by simp)
          have shorterPath : (span a b rest).length ≤ 18 := by
            have e := congrArg List.length eq
            rw [List.length_append] at e
            omega
          have validDigits : ∀ x ∈ span a b rest, x < 16 := by
            intro x hx
            have mem : x ∈ a := by rw [eq]; exact List.mem_append_left _ hx
            exact ok.2 a (by simp) x mem
          have e := compactRlp false shorterPath validDigits
          simp only [if_neg noSpan, pathBytes, if_true, Bool.false_eq_true, if_false,
            e, ih _ next smaller bound]

def root (client : Bool) (hash : Digest) (empty stop : Bytes) (read : Values) (xs : Paths) :=
  if xs = [] then empty else hash (build client hash read stop 19 [] xs)

theorem sameRoot (hash : Digest) (empty left right : Bytes) (read : Values)
    {n} (limit : n ≤ 2^64) :
    root true hash empty left read ((visits n).map indexKey) =
    root false hash empty right read ((baseline n).map key) := by
  obtain ⟨same, ordered⟩ := baselineSorted n
  have eq : (visits n).map indexKey = (visits n).map key := by
    apply List.map_congr_left
    intro i h
    have hi := List.mem_range.mp ((visitsAll n).mem_iff.mp h)
    exact clientKey (Nat.lt_of_lt_of_le hi limit)
  have depth : fits ((visits n).map key) 19 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have inside := List.mem_range.mp ((visitsAll n).mem_iff.mp hi)
    exact Nat.lt_succ_of_le (keyBounds (Nat.lt_of_lt_of_le inside limit)).2.1
  rw [eq, ← sameAsSort limit same ordered]
  unfold root
  rw [sameNode hash read left right [] (inputValid limit) depth (by decide)]

end Ghost.ReceiptTrie

#print axioms Ghost.ReceiptTrie.uniqueIndex
#print axioms Ghost.ReceiptTrie.lookupExact
#print axioms Ghost.ReceiptTrie.spanAll
#print axioms Ghost.ReceiptTrie.sameNode
#print axioms Ghost.ReceiptTrie.sameRoot
