import RangeRoot
import SelectPeak

namespace Ghost.Range

structure Path where
  count : Nat
  siblings : List Node
  others : List Node
  deriving DecidableEq

structure Position where
  prior : Nat
  total : Nat
  deriving DecidableEq

def Path.start (p : Path) (s : Slot) := p.others.take s.left.length
def Path.rest (p : Path) (s : Slot) := p.others.drop s.left.length

def Path.full (p : Path) (K : Hash) (s : Slot) (x : Node) :=
  p.start s ++ climb K s.offset x p.siblings :: p.rest s

def Path.calls (p : Path) (K : Hash) (s : Slot) (x : Node) :=
  bagFrames K p.count (p.full K s x) ++ frames K s.offset x p.siblings

def Path.before (p : Path) (s : Slot) :=
  toLeft s.offset p.siblings + weight (p.start s)

def Path.total (p : Path) (x : Node) := x.work + weight p.siblings + weight p.others

def Path.shape (p : Path) (s : Slot) :=
  p.siblings.length = s.height ∧ p.others.length = (peaks p.count).length - 1

instance (p : Path) (s : Slot) : Decidable (p.shape s) := by unfold Path.shape; infer_instance

structure Ready (i : Nat) (p : Path) (s : Slot) : Prop where
  width : p.count < 2^64
  here : locate (peaks p.count) i = some s
  shape : p.shape s

variable {p : Path} {s : Slot} {i : Nat}

theorem parts (ok : Ready i p s) :
    (p.start s).length = s.left.length ∧ (p.rest s).length = s.right.length ∧
    p.others.length = s.left.length + s.right.length := by
  have n := ok.shape.2
  rw [(found ok.here).split,List.length_append,List.length_cons] at n
  simp only [Path.start,Path.rest,List.length_take,List.length_drop]
  omega

theorem whole (p : Path) (s : Slot) : p.start s ++ p.rest s = p.others :=
  List.take_append_drop _ _

theorem fullCount (ok : Ready i p s) (K : Hash) (x : Node) :
    (p.full K s x).length = (peaks p.count).length := by
  obtain ⟨a,b,_⟩ := parts ok
  rw [Path.full,List.length_append,List.length_cons,a,b,(found ok.here).split,
    List.length_append,List.length_cons]

theorem exactShape (ok : Ready i p s) :
    i < p.count ∧ p.siblings.length ≤ 63 ∧ p.others.length ≤ 63 ∧
    (p.siblings.length+p.others.length)*nodeWidth ≤ 6048 := by
  have inside := (locateExact ok.width).mp ⟨s,ok.here⟩
  have size := safePosition ok.width (found ok.here)
  have parts' := parts ok
  have len := ok.shape.1
  unfold nodeWidth
  omega

theorem fullWeight (p : Path) (K : Hash) (s : Slot) (x : Node) :
    weight (p.full K s x) = p.total x := by
  have others := congrArg weight (whole p s)
  rw [weightAppend] at others
  rw [Path.full,weightAppend,weightCons,climbWork,Path.total]
  omega

theorem includesWork (p : Path) (s : Slot) (x : Node) :
    p.before s + x.work ≤ p.total x := by
  have bound := leftBound s.offset p.siblings
  have others := congrArg weight (whole p s)
  rw [weightAppend] at others
  unfold Path.before Path.total
  omega

theorem boundedPeak (p : Path) (K : Hash) (s : Slot) (x : Node) (ok : p.total x < capacity) :
    (climb K s.offset x p.siblings).fits := by
  rw [Node.fits,climbWork]
  unfold Path.total at ok
  omega

theorem fullNotEmpty (p : Path) (K : Hash) (s : Slot) (x : Node) : p.full K s x ≠ [] := by
  simp [Path.full]

end Ghost.Range

#print axioms Ghost.Range.parts
#print axioms Ghost.Range.whole
#print axioms Ghost.Range.fullCount
#print axioms Ghost.Range.exactShape
#print axioms Ghost.Range.fullWeight
#print axioms Ghost.Range.includesWork
#print axioms Ghost.Range.boundedPeak
#print axioms Ghost.Range.fullNotEmpty
