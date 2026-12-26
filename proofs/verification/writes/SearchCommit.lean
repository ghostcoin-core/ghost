import SearchReferences

namespace Ghost.Writes.Search
open Ghost.Writes.IndexSlots

-- One committed slot write. Account selection is fixed for this insert.
def store (db : Store) (edit : Write) : Store :=
  fun k => if k = edit.1 then edit.2 else db k

theorem replay (db : Store) (edits : List Write) (k v : Nat)
    (same : ∀ w ∈ edits, w.1 = k → w.2 = v)
    (origin : db k = v ∨ (k,v) ∈ edits) :
    edits.foldl store db k = v := by
  induction edits generalizing db with
  | nil => simpa using origin
  | cons e edits ih =>
    apply ih (store db e) (fun w mem => same w (List.mem_cons_of_mem _ mem))
    by_cases eq : k = e.1
    · left
      simp [store, eq, same e (by simp) eq.symm]
    · have absent : (k,v) ≠ e := fun h => eq (congrArg Prod.fst h)
      simpa [store, eq, absent] using origin

theorem reads (db : Store) (edits : List Write) (p : Pending) :
    lookup db (some (edits.foldl place p)) = edits.foldl store (lookup db (some p)) := by
  induction edits generalizing p with
  | nil => rfl
  | cons e edits ih =>
    rw [List.foldl_cons, ih, List.foldl_cons]
    have step : lookup db (some (place p e)) = store (lookup db (some p)) e := by
      funext k
      exact sameRead db p e k
    rw [step]

theorem listedWrites (edits : List Write) (p : Pending)
    (prior : ∀ k v, p.words k = some v → k ∈ p.order) :
    let out := edits.foldl place p
    ∀ k v, out.words k = some v → k ∈ out.order := by
  induction edits generalizing p with
  | nil => exact prior
  | cons e edits ih =>
    apply ih (place p e)
    intro k v found
    cases existing : p.words e.1 with
    | none =>
      simp [place, existing]
      by_cases eq : k = e.1
      · exact Or.inr eq
      · exact Or.inl (prior k v (by simpa [place,eq] using found))
    | some old =>
      simp [place, existing]
      by_cases eq : k = e.1
      · exact eq.symm ▸ prior _ _ existing
      · exact prior k v (by simpa [place,eq] using found)

-- A compressed batch, written once per distinct address in first-use
-- order, has the same final state as the full uncompressed edit stream.
theorem commitResult (db : Store) (edits : List Write) :
    (flush (edits.foldl place {})).foldl store db = edits.foldl store db := by
  have result : lookup db (some (edits.foldl place {})) = edits.foldl store db :=
    reads db edits {}
  rw [← result]
  funext k
  apply replay
  · intro w mem same
    obtain ⟨i,seen,rfl⟩ := List.mem_map.mp mem
    change i = k at same
    subst i
    obtain ⟨v,h⟩ := noMissing {} edits (by simp) k seen
    simp [lookup, pending, h]
  · simp only [lookup, pending, Option.getD_some]
    cases found : (edits.foldl place {}).words k with
    | none => exact .inl rfl
    | some v =>
      have seen := listedWrites edits {} (by simp) k v found
      exact .inr (List.mem_map.mpr ⟨k,seen,by simp [found]⟩)

def indexPart : Coordinate → Prop
  | .indexRoot | .branch .. => True
  | _ => False

theorem onlyIndex (here : Coordinate) (t : Tree) (ok : indexPart here)
    {e : Entry} (hit : e ∈ graph here t) : indexPart e.1 := by
  induction t generalizing here with
  | leaf p =>
    rcases List.mem_singleton.mp hit with rfl
    exact ok
  | branch id b l r ihl ihr =>
    rcases List.mem_cons.mp hit with rfl | rest
    · exact ok
    rcases List.mem_cons.mp rest with rfl | other
    · trivial
    rcases List.mem_append.mp other with left | right
    · exact ihl (.branch id 1) trivial left
    · exact ihr (.branch id 2) trivial right

theorem outsideHeader (x : Insertion) {e : Entry} (mem : e ∈ headers x) :
    ¬ indexPart e.1 := by
  cases h : x.layout <;> simp [headers, h] at mem <;>
    rcases mem with (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp [indexPart]

def Holds (addr : Address) (db : Store) (rows : List Entry) :=
  ∀ e ∈ rows, db (addr e.1) = e.2

def stream (rules : Paired.Rules Nat) (addr : Address) (db : Store) (x : Insertion) :=
  headers x ++ (nodeEdits rules addr db x).map nodeEntry ++ links x

-- The implication is required only on the finitely many graph and
-- insert coordinates at hand. Address derivation itself stays opaque.
def Separate (addr : Address) (observed edits : List Entry) :=
  ∀ a ∈ observed, ∀ b ∈ edits, addr b.1 = addr a.1 → b.1 = a.1

theorem streamIndex (rules : Paired.Rules Nat) (addr : Address) (db : Store)
    (x : Insertion) {e : Entry} (mem : e ∈ stream rules addr db x) (part : indexPart e.1) :
    e ∈ links x := by
  rcases List.mem_append.mp mem with other | out
  · rcases List.mem_append.mp other with header | node
    · exact False.elim (outsideHeader x header part)
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp node
      exact False.elim part
  · exact out

theorem graphWritten (rules : Paired.Rules Nat) (derive : Derive) (tag : List Nat)
    (db : Store) (x : Insertion) (t u : Tree) (e : Point) (d : Nat) (spot : Focus)
    (changedAt : Rewrite spot e d (graph start t) (graph start u))
    (exactLinks : links x = replace e d spot) (distinct : (names (graph start u)).Nodup)
    (prior : Holds (direct derive tag) db (graph start t))
    (apart : Separate (direct derive tag) (graph start u) (stream rules (direct derive tag) db x)) :
    Holds (direct derive tag) ((flush (ready rules derive tag db x)).foldl store db)
      (graph start u) := by
  rw [samePlan, reference, commitResult]
  intro a mem
  apply replay
  · intro w written eq
    obtain ⟨b, assigned, rfl⟩ := List.mem_map.mp written
    have same := apart a mem b assigned eq
    have part : indexPart b.1 := same.symm ▸ onlyIndex start u trivial mem
    have set := streamIndex rules (direct derive tag) db x assigned part
    rw [exactLinks] at set
    exact oneValue _ distinct (changed changedAt set) mem same
  · rcases covered changedAt mem with set | old
    · rw [←exactLinks] at set
      exact .inr (List.mem_map.mpr ⟨a,List.mem_append_right _ set,rfl⟩)
    · exact .inl (prior a old)

#print axioms replay
#print axioms reads
#print axioms listedWrites
#print axioms commitResult
#print axioms onlyIndex
#print axioms outsideHeader
#print axioms streamIndex
#print axioms graphWritten

end Ghost.Writes.Search
