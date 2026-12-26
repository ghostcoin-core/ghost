import SiblingFold

namespace Ghost.StreamPaths
open Ghost.Opening Ghost.Opening.Frontier

-- position is a proof annotation. Generic Rust Opening<T> stores only
-- the item supplied at that position and the evolving sibling buffer.
structure Entry (T : Type) where
  position : Nat
  item : T
  path : Layer

structure State (T : Type) where
  count : Nat
  front : Front
  first : Offsets
  pending : List (Entry T)
  cached : Option Digest

variable {T : Type}

def positions (rows : List (Entry T)) := rows.map fun r => (r.position,r.item)

def rewriteAt (work : List Write) (i : Nat) (r : Entry T) :=
  {r with path := update i r.path work}

def writeAll (work : List Write) (rows : List (Entry T)) := rows.mapIdx (rewriteAt work)

theorem keptOrder (work) (rows : List (Entry T)) :
    positions (writeAll work rows) = positions rows := by
  apply List.ext_getElem?
  intro i
  simp only [positions,writeAll,List.getElem?_map,List.getElem?_mapIdx]
  cases rows[i]? <;> rfl

theorem rankOf {work rows i} {r : Entry T} :
    (writeAll work rows)[i]? = some r ↔ ∃ old, rows[i]? = some old ∧ rewriteAt work i old = r := by
  rw [writeAll,List.getElem?_mapIdx,Option.map_eq_some_iff]

def fresh (p : Nat) (item : Option T) : List (Entry T) :=
  match item with
  | none => []
  | some t => [⟨p,t,fun _ _ => 0⟩]

def startState (T : Type) : State T := ⟨0,blank,fun _ => 0,[],none⟩

def forget (s : State T) : State T := {s with first := fun _ => resetStart, pending := []}

def plan (K : Hash) (tag : List Nat) (h : Nat) (s : State T) (leaf : Digest) :=
  carry K tag s.front s.first h 0 s.count ⟨leaf,s.pending.length⟩

def add (K : Hash) (tag : List Nat) (h : Nat) (s : State T) (leaf : Digest) (item : Option T) :
    State T :=
  let todo := plan K tag h s leaf
  ⟨s.count+1,todo.front,todo.first,writeAll todo.work (s.pending ++ fresh s.count item),none⟩

def prefixRoot (K : Hash) (tag : List Nat) (h : Nat) (s : State T) :=
  s.cached.getD (finish K tag s.front s.first 0 h s.count).root

def read (K : Hash) (tag : List Nat) (h : Nat) (s : State T) : Digest × State T :=
  let root := prefixRoot K tag h s
  (root,{s with cached := some root})

def close (K : Hash) (tag : List Nat) (h : Nat) (s : State T) :=
  finish K tag s.front s.first s.pending.length h s.count

structure Frozen (T : Type) where
  root : Digest
  rows : List (Entry T)
  after : State T

def freeze (K : Hash) (tag : List Nat) (h : Nat) (s : State T) : Frozen T :=
  let todo := close K tag h s
  ⟨todo.root,writeAll todo.work s.pending,{forget s with cached := some todo.root}⟩

structure Valid (K : Hash) (tag : List Nat) (h : Nat) (s : State T) (a : Layer) : Prop where
  tree : Correct K tag h s.count s.front a
  present : ∀ p < s.count, a p ≠ zero K tag 0
  cached : ∀ x, s.cached = some x → x = levels K tag 0 a h 0
  bound : Bounded s.first s.pending.length
  rows : ∀ i r, s.pending[i]? = some r →
    r.position < s.count ∧ Marks s.first i h 0 s.count r.position ∧
      Partial K tag r.path h 0 s.count r.position a

variable {K : Hash} {tag : List Nat} {a : Layer} {h n p i : Nat}
  {s : State T} {r : Entry T} {leaf : Digest} {item : Option T}

theorem initially (K tag h T) :
    Valid K tag h (startState T) (fun _ => zero K tag 0) := by
  exact ⟨⟨Nat.zero_le _,start ..,fun _ _ => rfl⟩,fun _ bad => by contradiction,
    fun _ bad => by contradiction,fun _ => Nat.zero_le _,by simp [startState]⟩

theorem clearValid (v : Valid K tag h s a) : Valid K tag h (forget s) a := by
  exact ⟨v.tree,v.present,v.cached,fun _ => Nat.zero_le _,by simp [forget]⟩

theorem addOrder (K tag h) (s : State T) (leaf item) :
    positions (add K tag h s leaf item).pending =
      positions s.pending ++ (item.toList.map fun x => (s.count,x)) := by
  simp only [add,keptOrder]
  cases item <;> simp [fresh,positions]

theorem beforeCarry (v : Valid K tag h s a) (e : (s.pending ++ fresh s.count item)[i]? = some r) :
    r.position ≤ s.count ∧ Marks s.first i h 0 s.count r.position ∧
    (s.pending.length ≤ i ↔ s.count ≤ r.position) ∧
    Partial K tag r.path h 0 s.count r.position a := by
  rw [List.getElem?_append] at e
  split at e
  · obtain ⟨within,mark,known⟩ := v.rows _ _ e
    exact ⟨by omega,mark,by omega,known⟩
  next later =>
    cases item with
    | none => simp [fresh] at e
    | some t =>
      simp only [fresh,List.getElem?_singleton] at e
      split at e
      next exactPos =>
        have : i = s.pending.length := by omega
        subst i
        cases e
        exact ⟨Nat.le_refl _,newMark v.bound _ _ _,by simp,noEarlier ..⟩
      · contradiction

theorem planSafe (v : Valid K tag h s a) (leaf : Digest) (item : Option T) :
    let q := (s.pending ++ fresh s.count item).length
    Ordered q (plan K tag h s leaf).work ∧ Bounded (plan K tag h s leaf).first q := by
  have longer : s.pending.length ≤ (s.pending ++ fresh s.count item).length := by simp
  refine carrySafe (fun j => Nat.le_trans (v.bound j) longer) longer ?_
  intro j hj
  obtain ⟨within,mark,loc,_⟩ := beforeCarry v (List.getElem?_eq_getElem hj)
  exact ⟨_,within,mark,loc⟩

theorem addValid (v : Valid K tag h s a) (room : s.count < 2^h)
    (nonempty : leaf ≠ zero K tag 0) (item : Option T) :
    Valid K tag h (add K tag h s leaf item) (patch a s.count leaf) := by
  refine ⟨?_,?_,fun _ bad => by contradiction,?_,?_⟩
  · simp only [add,plan,carryHash]
    exact extended v.tree room leaf
  · intro j hj
    change j < s.count+1 at hj
    rw [patch]
    split
    · exact nonempty
    · exact v.present j (by omega)
  · simp only [add,writeAll,List.length_mapIdx]
    exact (planSafe v leaf item).2
  · intro j x hx
    simp only [add,rankOf] at hx
    obtain ⟨old,he,rfl⟩ := hx
    obtain ⟨within,mark,loc,known⟩ := beforeCarry v he
    exact ⟨Nat.lt_succ_of_le within,carryMarks mark loc,
      carryPartial v.tree.model within mark loc known⟩

theorem prefixCorrect (v : Valid K tag h s a) :
    prefixRoot K tag h s = levels K tag 0 a h 0 := by
  rw [prefixRoot]
  cases e : s.cached with
  | none => exact finishSpec v.tree _ _
  | some x => exact v.cached x e

theorem rootRead (v : Valid K tag h s a) :
    read K tag h s = (levels K tag 0 a h 0,{s with cached := some (levels K tag 0 a h 0)}) ∧
    Valid K tag h (read K tag h s).2 a := by
  simp only [read,prefixCorrect v]
  exact ⟨trivial,v.tree,v.present,by simp +contextual,v.bound,v.rows⟩

theorem freezeCuts (v : Valid K tag h s a) : Ordered s.pending.length (close K tag h s).work := by
  unfold close finish
  split
  · simp [Ordered]
  · refine climbSafe v.bound (Nat.le_refl _) ?_
    intro j hj
    obtain ⟨within,mark,_⟩ := v.rows _ _ (List.getElem?_eq_getElem hj)
    exact ⟨_,Nat.le_of_lt within,mark,by simp only; omega⟩

theorem freezeRead (v : Valid K tag h s a) :
    (freeze K tag h s).root = levels K tag 0 a h 0 ∧
    positions (freeze K tag h s).rows = positions s.pending ∧
    Valid K tag h (freeze K tag h s).after a ∧
    (freeze K tag h s).after.pending = [] ∧
    (∀ j, (freeze K tag h s).after.first j = 0) := by
  have hashed := finishSpec v.tree s.first s.pending.length
  simp only [freeze,close,hashed,keptOrder]
  have cleared := clearValid v
  exact ⟨trivial,trivial,⟨cleared.tree,cleared.present,by simp +contextual,cleared.bound,cleared.rows⟩,
    rfl,fun _ => rfl⟩

theorem freezeEntry (v : Valid K tag h s a) (e : (freeze K tag h s).rows[i]? = some r) :
    r.position < s.count ∧ Finished K tag r.path h 0 r.position a := by
  obtain ⟨old,he,rfl⟩ := rankOf.mp e
  obtain ⟨within,mark,known⟩ := v.rows _ _ he
  obtain ⟨idx,_⟩ := List.getElem?_eq_some_iff.mp he
  exact ⟨within,finishPath v.tree within idx mark known⟩

theorem freezeResult (v : Valid K tag h s a) (e : (freeze K tag h s).rows[i]? = some r) :
    (∀ j < h, r.path j = levels K tag 0 a j (adjacent (r.position / 2^j))) ∧
    rebuild K tag r.path h 0 r.position (a r.position) = (freeze K tag h s).root := by
  obtain ⟨within,done⟩ := freezeEntry v e
  refine ⟨fun j hj => by simpa using siblingAt done hj,?_⟩
  rw [finishedRoot done (Nat.lt_of_lt_of_le within v.tree.fits),(freezeRead v).1]

end Ghost.StreamPaths

#print axioms Ghost.StreamPaths.keptOrder
#print axioms Ghost.StreamPaths.rankOf
#print axioms Ghost.StreamPaths.initially
#print axioms Ghost.StreamPaths.clearValid
#print axioms Ghost.StreamPaths.addOrder
#print axioms Ghost.StreamPaths.beforeCarry
#print axioms Ghost.StreamPaths.planSafe
#print axioms Ghost.StreamPaths.addValid
#print axioms Ghost.StreamPaths.prefixCorrect
#print axioms Ghost.StreamPaths.rootRead
#print axioms Ghost.StreamPaths.freezeCuts
#print axioms Ghost.StreamPaths.freezeRead
#print axioms Ghost.StreamPaths.freezeEntry
#print axioms Ghost.StreamPaths.freezeResult
