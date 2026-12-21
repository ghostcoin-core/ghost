import RangeUniqueness

namespace Ghost.Range

-- Record exactly the internal pairs used below the peaks, with the
-- parent first. The binding hypothesis need only cover these finite lists.
inductive TreeLog (K : Hash) : Nat → List Node → Node → List Bytes → Prop
  | one (x : Node) : TreeLog K 0 [x] x []
  | join {h xs ys a b u v} : TreeLog K h xs a u → TreeLog K h ys b v →
      TreeLog K (h+1) (xs++ys) (merge K a b) (nodeInput a b :: u++v)

inductive ForestLog (K : Hash) : List Nat → List Node → List Node → List Bytes → Prop
  | nil : ForestLog K [] [] [] []
  | cons {h hs tree rest top roots u v} : TreeLog K h tree top u →
      ForestLog K hs rest roots v → ForestLog K (h::hs) (tree++rest) (top::roots) (u++v)

variable {K : Hash} {xs ys roots other : List Node} {h : Nat}
  {x y : Node} {hs : List Nat} {u v : List Bytes}

theorem treeRecorded (a : Perfect K h xs x) : ∃ u, TreeLog K h xs x u := by
  induction a with
  | one => exact ⟨_,.one _⟩
  | join _ _ l r => exact ⟨_,.join l.choose_spec r.choose_spec⟩

theorem forestRecorded (a : Forest K hs xs roots) : ∃ u, ForestLog K hs xs roots u := by
  induction a with
  | nil => exact ⟨_,.nil⟩
  | cons t _ ih => exact ⟨_,.cons (treeRecorded t).choose_spec ih.choose_spec⟩

theorem recordedTree (a : TreeLog K h xs x u) :
    Perfect K h xs x ∧ u.length + 1 = xs.length := by
  induction a with
  | one => exact ⟨.one _,rfl⟩
  | join _ _ l r =>
    refine ⟨.join l.1 r.1,?_⟩
    simp only [List.length_append,List.length_cons]
    omega

theorem recordedForest (a : ForestLog K hs xs roots u) :
    Forest K hs xs roots ∧ u.length + roots.length = xs.length := by
  induction a with
  | nil => exact ⟨.nil,rfl⟩
  | cons t _ ih =>
    obtain ⟨tree,c⟩ := recordedTree t
    refine ⟨.cons tree ih.1,?_⟩
    simp only [List.length_append,List.length_cons]
    omega

theorem boundTree (a : TreeLog K h xs x u) (b : TreeLog K h ys y v)
    (room : x.fits) (equal : x = y) (bind : Binds K u v) : xs = ys := by
  induction a generalizing ys y v with
  | one x =>
    cases b with
    | one y => rw [equal]
  | join _ _ l r =>
    cases b with
    | join c d =>
      obtain ⟨parent,kids⟩ := headBind bind
      obtain ⟨one,two⟩ := joint kids
      have fit := childrenFit room
      obtain ⟨left,right⟩ := recoverPair room (equal ▸ room) parent equal
      rw [l c fit.1 left one,r d fit.2 right two]

theorem boundForest (a : ForestLog K hs xs roots u) (b : ForestLog K hs ys other v)
    (room : weight roots < capacity) (equal : roots = other) (bind : Binds K u v) :
    xs = ys := by
  induction a generalizing ys other v with
  | nil => cases b; rfl
  | cons t _ ih =>
    cases b with
    | cons w rest =>
      obtain ⟨l,r⟩ := List.cons.inj equal
      obtain ⟨front,back⟩ := joint bind
      rw [weightCons] at room
      rw [boundTree t w (by unfold Node.fits; omega) l front,ih rest (by omega) r back]

end Ghost.Range

#print axioms Ghost.Range.treeRecorded
#print axioms Ghost.Range.forestRecorded
#print axioms Ghost.Range.recordedTree
#print axioms Ghost.Range.recordedForest
#print axioms Ghost.Range.boundTree
#print axioms Ghost.Range.boundForest
