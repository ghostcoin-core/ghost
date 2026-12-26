import SearchSplice
import SlotInsert

namespace Ghost.Writes.Search
open Ghost.Writes.IndexSlots

-- Each subtree has one incoming pointer. Each branch adds a bit and
-- two child pointers. Enumeration order is immaterial to this inventory.
def inside : Tree → List Entry
  | .leaf _ => []
  | .branch id i l r =>
    (.branch id 0, i) ::
      (((.branch id 1, ref l) :: inside l) ++ ((.branch id 2, ref r) :: inside r))

def graph (here : Coordinate) (t : Tree) : List Entry :=
  (here, ref t) :: inside t

def oldWord (spot : Focus) : Entry := (spot.reference, ref spot.subtree)

def replace (e : Point) (d : Nat) (spot : Focus) : List Entry :=
  let dir := (turn e.key d).toNat
  [(.branch e.pos 0, d), (.branch e.pos (1+dir), e.pos <<< 1),
   (.branch e.pos (1+(1-dir)), ref spot.subtree),
   (spot.reference, (e.pos <<< 1) ||| 1)]

def Rewrite (spot : Focus) (e : Point) (d : Nat) (before after : List Entry) :=
  ∃ rest, before.Perm (oldWord spot :: rest) ∧ after.Perm (replace e d spot ++ rest)

variable {spot : Focus} {e : Point} {d : Nat} {before after : List Entry}

theorem surrounding (h : Rewrite spot e d before after) (front back : List Entry) :
    Rewrite spot e d (front ++ (before ++ back)) (front ++ (after ++ back)) := by
  obtain ⟨rest, old, fresh⟩ := h
  refine ⟨front ++ (rest ++ back), ?_, ?_⟩
  · exact ((old.append_right back).append_left front).trans List.perm_middle
  · apply ((fresh.append_right back).append_left front).trans
    rw [List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _

theorem moveLast (first second third fourth : Entry) (rest : List Entry) :
    (first :: second :: third :: (rest ++ [fourth])).Perm
      (second :: fourth :: third :: first :: rest) := by
  have move : (third :: (rest ++ [fourth])).Perm (fourth :: third :: rest) := by
    simpa using (List.perm_middle (a := fourth) (l₁ := third :: rest) (l₂ := []))
  exact ((move.cons second).cons first).trans
    (List.perm_middle (a := first) (l₁ := [second,fourth,third]) (l₂ := rest)).symm

theorem insertHere (here : Coordinate) (e : Point) (d : Nat) (t : Tree) :
    Rewrite ⟨here,t⟩ e d (graph here t) (graph here (join e d t)) := by
  refine ⟨inside t, List.Perm.refl _, ?_⟩
  cases dir : turn e.key d
  · simp only [join, dir, Bool.false_eq_true, if_false, replace, Bool.toNat_false]
    exact (List.perm_middle (a := (here,(e.pos <<< 1) ||| 1))
      (l₁ := [(.branch e.pos 0, d),(.branch e.pos 1,e.pos <<< 1),(.branch e.pos 2,ref t)])
      (l₂ := inside t)).symm
  · simp only [join, dir, if_true, replace, Bool.toNat_true]
    exact moveLast (here, (e.pos <<< 1) ||| 1) (.branch e.pos 0,d)
      (.branch e.pos 1,ref t) (.branch e.pos 2,e.pos <<< 1) (inside t)

-- No placement hypothesis is needed. The pointer selected by taking
-- the saved prefix is exactly the old entry removed by this rewrite.
theorem pointerUpdate (t : Tree) (here : Coordinate) (e : Point) (d : Nat) :
    Rewrite (focus (visit e.key here t) d) e d (graph here t) (graph here (splice e d t)) := by
  induction t generalizing here with
  | leaf p => exact insertHere here e d (.leaf p)
  | branch id b l r ihl ihr =>
    by_cases more : b < d
    · cases dir : turn e.key b
      · simp only [visit, dir, Bool.false_eq_true, if_false, traceHead, more, if_true, splice,
          advance, decide_true]
        exact surrounding (ihl (child id false))
          [(here,(id <<< 1) ||| 1),(.branch id 0,b)] (graph (.branch id 2) r)
      · simp only [visit, dir, if_true, traceHead, more, splice, advance, decide_true]
        have h := surrounding (ihr (child id true))
          ([(here,(id <<< 1) ||| 1),(.branch id 0,b)] ++ graph (.branch id 1) l) []
        simp only [List.append_nil, List.append_assoc] at h
        exact h
    · simp only [visit, traceHead, more, if_false, splice, advance, decide_false,
        Bool.false_eq_true]
      exact insertHere here e d (.branch id b l r)

def names (rows : List Entry) := rows.map Prod.fst
def Unused (pos : Nat) (rows : List Entry) :=
  ∀ field, Coordinate.branch pos field ∉ names rows

theorem newNames (spot : Focus) (e : Point) (d : Nat) (rest : List Entry) :
    (names (replace e d spot ++ rest)).Perm
      (.branch e.pos 0 :: .branch e.pos 1 :: .branch e.pos 2 ::
       names (oldWord spot :: rest)) := by
  cases h : turn e.key d
  · simp only [names, replace, h, Bool.toNat_false]
    exact List.Perm.refl _
  · simp only [names, replace, h, Bool.toNat_true]
    exact (List.Perm.swap (Coordinate.branch e.pos 1) (.branch e.pos 2)
      (names (oldWord spot :: rest))).cons _

theorem inventory (h : Rewrite spot e d before after) :
    (names after).Perm (.branch e.pos 0 :: .branch e.pos 1 :: .branch e.pos 2 :: names before) := by
  obtain ⟨rest, old, fresh⟩ := h
  exact ((fresh.map Prod.fst).trans (newNames _ _ _ _)).trans
    ((((old.map Prod.fst).symm.cons _).cons _).cons _)

theorem noClash (h : Rewrite spot e d before after) (prior : (names before).Nodup)
    (free : Unused e.pos before) : (names after).Nodup := by
  rw [(inventory h).nodup_iff]
  simp [free 0, free 1, free 2, prior]

theorem covered (h : Rewrite spot e d before after) {w : Entry} (mem : w ∈ after) :
    w ∈ replace e d spot ∨ w ∈ before := by
  obtain ⟨rest, old, fresh⟩ := h
  rcases List.mem_append.mp (fresh.mem_iff.mp mem) with new | same
  · exact .inl new
  · exact .inr (old.mem_iff.mpr (List.mem_cons_of_mem _ same))

theorem changed (h : Rewrite spot e d before after) {w : Entry} (mem : w ∈ replace e d spot) :
    w ∈ after := by
  obtain ⟨rest, _, fresh⟩ := h
  exact fresh.mem_iff.mpr (List.mem_append_left _ mem)

theorem oneValue (xs : List Entry) (unique : (names xs).Nodup)
    {a b : Entry} (left : a ∈ xs) (right : b ∈ xs) (same : a.1 = b.1) : a.2 = b.2 := by
  induction xs with
  | nil => contradiction
  | cons e rest ih =>
    have split := List.nodup_cons.mp unique
    rcases List.mem_cons.mp left with rfl | mem <;>
      rcases List.mem_cons.mp right with rfl | other
    · rfl
    · exact False.elim (split.1 (List.mem_map.mpr ⟨_, other, same.symm⟩))
    · exact False.elim (split.1 (List.mem_map.mpr ⟨_, mem, same⟩))
    · exact ih split.2 mem other

#print axioms surrounding
#print axioms moveLast
#print axioms insertHere
#print axioms pointerUpdate
#print axioms newNames
#print axioms inventory
#print axioms noClash
#print axioms covered
#print axioms changed
#print axioms oneValue

end Ghost.Writes.Search
