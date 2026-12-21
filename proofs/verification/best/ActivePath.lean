import Std

namespace Ghost.Best

-- Id is an opaque name for a held block hash. A single immutable
-- record supplies that hash's number, parent and total work.
abbrev Id := Nat
abbrev Path := List Id

structure Store where
  pin : Id
  start : Nat
  number : Id → Nat
  parent : Id → Id
  work : Id → Nat

def height (s : Store) (a : Path) := s.start + (a.length-1)

def lookup (s : Store) (a : Path) (h : Nat) :=
  if h < s.start then none else a[h-s.start]?

structure Linked (s : Store) (a : Path) : Prop where
  base : a[0]? = some s.pin
  number : ∀ {i h}, a[i]? = some h → s.number h = s.start + i
  parent : ∀ {i h}, a[i+1]? = some h → a[i]? = some (s.parent h)

variable {s : Store} {a b : Path} {i j x h : Nat}

theorem inList (member : a[i]? = some x) : i < a.length :=
  (List.getElem?_eq_some_iff.mp member).choose

theorem readCell (member : a[i]? = some x) :
    a.take (i+1) = a.take i ++ [x] := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp member
  rw [List.take_succ_eq_append_getElem lt,eq]

theorem anchored (link : Linked s a) : 0 < a.length := inList link.base

theorem atOffset (s : Store) (a : Path) (i : Nat) : lookup s a (s.start+i) = a[i]? := by
  rw [lookup,if_neg (by omega : ¬s.start+i < s.start),Nat.add_sub_cancel_left]

theorem recorded (link : Linked s a) (member : a[i]? = some x) :
    lookup s a (s.number x) = some x := by rw [link.number member,atOffset,member]

theorem singleHeight (left : Linked s a) (right : Linked s b)
    (old : a[i]? = some x) (new : b[j]? = some x) : i = j := by
  have eq := (left.number old).symm.trans (right.number new)
  omega

theorem indexed (link : Linked s a) : lookup s a h = some x ↔ s.number x = h ∧ x ∈ a := by
  constructor
  · intro eq
    unfold lookup at eq
    split at eq
    · contradiction
    · exact ⟨by rw [link.number eq]; omega,List.mem_iff_getElem?.mpr ⟨_,eq⟩⟩
  · rintro ⟨rfl,mem⟩
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    exact recorded link hi

theorem sharedPast (left : Linked s a) (right : Linked s b)
    (old : a[i]? = some x) (new : b[i]? = some x) :
    a.take (i+1) = b.take (i+1) := by
  induction i generalizing x with
  | zero => rw [readCell old,readCell new]; rfl
  | succ i ih =>
    rw [readCell old,readCell new,ih (left.parent old) (right.parent new)]

theorem belowTip (link : Linked s a) (mem : x ∈ a) :
    s.start ≤ s.number x ∧ s.number x ≤ height s a := by
  obtain ⟨i,hx⟩ := List.mem_iff_getElem?.mp mem
  have lt := inList hx
  rw [link.number hx,height]
  omega

theorem tipCell (link : Linked s a) :
    ∃ x, a[a.length-1]? = some x ∧ height s a = s.number x := by
  have lt := anchored link
  have mem := List.getElem?_eq_getElem (l := a) (i := a.length-1) (by omega)
  exact ⟨_,mem,(link.number mem).symm⟩

end Ghost.Best

#print axioms Ghost.Best.inList
#print axioms Ghost.Best.readCell
#print axioms Ghost.Best.anchored
#print axioms Ghost.Best.atOffset
#print axioms Ghost.Best.recorded
#print axioms Ghost.Best.singleHeight
#print axioms Ghost.Best.indexed
#print axioms Ghost.Best.sharedPast
#print axioms Ghost.Best.belowTip
#print axioms Ghost.Best.tipCell
