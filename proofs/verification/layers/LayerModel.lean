import ActiveWires

namespace Ghost.Layers

abbrev Digest (F : Type) := Fin digestSize → F
abbrev Binding (F : Type) := Fin bindingSize → F

structure Public (F : Type) where
  binding : Binding F
  first : Digest F
  last : Digest F
  count : F

structure Input (F R : Type) where
  absorb : Digest F → R → Digest F
  scope : R → Binding F
  verified : R → Prop

variable {F R X : Type} (o : Ops F) (k : Input F R)

def valid (a : Binding F) (xs : List R) :=
  ∀ r ∈ xs, k.scope r = a ∧ k.verified r

structure Covers (limit : Nat) (p : Public F) (xs : List R) : Prop where
  scope : valid k p.binding xs
  bounded : xs.length ≤ limit
  reaches : xs.foldl k.absorb p.first = p.last
  count : p.count = o.enc xs.length

def choose (b : F) (x y : Digest F) : Digest F := fun i => select o b (x i) (y i)

theorem takeNext (x y : Digest F) : choose o (o.enc 1) x y = x :=
  funext fun _ => active o _ _

theorem takePrev (x y : Digest F) : choose o (o.enc 0) x y = y :=
  funext fun _ => inactive o _ _

/-- A common interface for leaf and nested loops. Index and join checks
    belong to the nested case, while each batch slot has weight one. -/
structure Level (F R X : Type) where
  part : X → List R
  weight : X → F
  next : Digest F → X → Digest F
  check : Nat → Digest F → F → X → Prop

def Implements (a : Binding F) (width : Nat) (l : Level F R X) :=
  ∀ i d x, l.check i d (o.enc 1) x →
    valid k a (l.part x) ∧ (l.part x).length ≤ width ∧
    l.weight x = o.enc (l.part x).length ∧ l.next d x = (l.part x).foldl k.absorb d

inductive Steps (l : Level F R X) :
    Nat → Digest F → F → List (F × X) → Digest F → F → Prop
  | done {i d t} : Steps l i d t [] d t
  | more {i d t b x tail out n} :
      l.check i d b x →
      Steps l (i+1) (choose o b (l.next d x) d) (o.add (o.mul b (l.weight x)) t) tail out n →
      Steps l i d t ((b,x) :: tail) out n

def Ends (l : Level F R X) (p : Public F) (cap : Nat) (slots : List (F × X)) :=
  slots.length = cap ∧ Rows o (o.enc 1) (slots.map Prod.fst) ∧
  Steps o l 0 p.first (o.enc 0) slots p.last p.count

def emit (l : Level F R X) (s : List (F × X)) := s.flatMap fun p => l.part p.2

theorem appendValid {a : Binding F} {xs ys : List R} (hx : valid k a xs) (hy : valid k a ys) :
    valid k a (xs ++ ys) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hx r) (hy r)

theorem emittedLength {l : Level F R X} {s : List (F × X)}
    {a width} (impl : Implements o k a width l)
    (ones : s.map Prod.fst = List.replicate s.length (o.enc 1))
    {i d t out n} (run : Steps o l i d t s out n) :
    (emit l s).length ≤ s.length * width := by
  induction run with
  | done => simp [emit]
  | @more i d t b x tail out n chk rest ih =>
    simp only [List.map_cons,List.length_cons,List.replicate_succ,List.cons.injEq] at ones
    rw [ones.1] at chk
    have len := (impl _ _ _ chk).2.1
    have prev := ih ones.2
    change (l.part x ++ emit l tail).length ≤ _
    rw [List.length_append,List.length_cons,Nat.succ_mul]
    omega

end Ghost.Layers

#print axioms Ghost.Layers.takeNext
#print axioms Ghost.Layers.takePrev
#print axioms Ghost.Layers.appendValid
#print axioms Ghost.Layers.emittedLength
