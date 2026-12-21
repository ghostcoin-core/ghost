import Position

/- A proof is the finite list of serialized nodes actually fetched. The
   result distinguishes rejection, absence and an authenticated value.
   Resolve any embedded children inside one deterministic decode step. -/
namespace Ghost.Opening

abbrev RlpBytes := List Nat
abbrev TrieProof := List RlpBytes

inductive Hop where
  | absent
  | value (data : RlpBytes)
  | child (rest digest : RlpBytes)
  deriving DecidableEq

abbrev Decode := RlpBytes → RlpBytes → Option Hop
abbrev Answer := Option RlpBytes

def walk (K : Hash) (decode : Decode) (want key : RlpBytes) : TrieProof → Option Answer
  | [] => none
  | node :: more =>
    if rawBytes (K node) = want then
      match decode node key with
      | none => none
      | some .absent => if more = [] then some none else none
      | some (.value v) => if more = [] then some (some v) else none
      | some (.child k h) => walk K decode h k more
    else none

def authentic (K : Hash) (read : Decode) (root : Digest) (i : TxIndex)
    (xs : TrieProof) (v : Answer) :=
  walk K read (rawBytes root) (route i) xs = some v

def pairwiseBound (K : Hash) (xs ys : TrieProof) :=
  ∀ a ∈ xs, ∀ b ∈ ys, Agrees K a b

theorem rawSame {a b : Digest} (h : rawBytes a = rawBytes b) : a = b := by
  funext i
  exact Fin.ext (congrFun (vectorInjective h) i)

theorem uniqueWalk {K read h key xs ys x y}
    (bound : pairwiseBound K xs ys)
    (a : walk K read h key xs = some x)
    (b : walk K read h key ys = some y) : xs = ys ∧ x = y := by
  induction xs generalizing ys h key with
  | nil => simp [walk] at a
  | cons node rest ih =>
    cases ys with
    | nil => simp [walk] at b
    | cons node' tail =>
      rw [walk] at a b
      split at a <;> try contradiction
      rename_i l
      split at b <;> try contradiction
      rename_i r
      have eq := bound node (.head _) node' (.head _) (rawSame (l.trans r.symm))
      subst node'
      cases e : read node key with
      | none => rw [e] at a
                contradiction
      | some step =>
        cases step with
        | absent | value =>
          simp only [e] at a b
          split at a <;> try contradiction
          rename_i u
          split at b <;> try contradiction
          rename_i v
          exact ⟨by rw [u,v], Option.some.inj (a.symm.trans b)⟩
        | child k d =>
          simp only [e] at a b
          have sub : pairwiseBound K rest tail :=
            fun p hp q hq => bound p (.tail _ hp) q (.tail _ hq)
          have u := ih sub a b
          exact ⟨congrArg (List.cons node) u.1, u.2⟩

theorem uniqueIndex {K read root i xs ys x y}
    (bound : pairwiseBound K xs ys)
    (a : authentic K read root i xs x)
    (b : authentic K read root i ys y) : x = y :=
  (uniqueWalk bound a b).2

theorem presentNotAbsent {K read root i xs ys v}
    (bound : pairwiseBound K xs ys)
    (a : authentic K read root i xs (some v)) :
    ¬ authentic K read root i ys none := by
  intro b
  exact Option.noConfusion (uniqueIndex bound a b)

theorem keyLength (xs : List Nat) : (pathKey xs).length = 2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [pathKey,List.length_cons,List.length_cons,List.length_cons,ih]; omega

theorem indexDepth (i : TxIndex) : (route i).length ≤ 19 := by
  rw [route, keyLength]
  have upper := (positionRange i.isLt).2.1
  unfold encodePosition
  split
  · decide
  split
  · simp
  simp only [List.length_cons, fixed,List.length_ofFn]
  omega

def advances (read : Decode) :=
  ∀ n k rest d, read n k = some (.child rest d) → rest.length < k.length

theorem walkLength {K read h k xs x} (progress : advances read)
    (ok : walk K read h k xs = some x) : xs.length ≤ k.length + 1 := by
  induction xs generalizing h k with
  | nil => simp
  | cons node rest ih =>
    rw [walk] at ok
    split at ok <;> try contradiction
    cases e : read node k with
    | none => simp [e] at ok
    | some step =>
      cases step with
      | absent | value =>
        simp only [e] at ok
        split at ok <;> try contradiction
        rename_i s
        simp [s]
      | child key d =>
        simp only [e] at ok
        have a := ih ok
        have b := progress _ _ _ _ e
        rw [List.length_cons]
        omega

theorem proofBound {K read root i xs v} (progress : advances read)
    (ok : authentic K read root i xs v) : xs.length ≤ 20 := by
  have length := walkLength progress ok
  have limit := indexDepth i
  omega

end Ghost.Opening
#print axioms Ghost.Opening.rawSame
#print axioms Ghost.Opening.uniqueWalk
#print axioms Ghost.Opening.uniqueIndex
#print axioms Ghost.Opening.presentNotAbsent
#print axioms Ghost.Opening.keyLength
#print axioms Ghost.Opening.indexDepth
#print axioms Ghost.Opening.walkLength
#print axioms Ghost.Opening.proofBound
