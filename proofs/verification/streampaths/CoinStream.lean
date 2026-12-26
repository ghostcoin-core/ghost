import ResumeMarks

namespace Ghost.StreamPaths
open Ghost.Opening Ghost.Opening.Frontier

-- The only digest test is equality of all 32 bytes.
def same (x y : Digest) := decide (∀ i, x i = y i)

theorem sameOk {x y : Digest} : same x y ↔ x = y := by
  simp only [same,decide_eq_true_eq]
  exact ⟨fun h => funext h,by rintro rfl i; rfl⟩

theorem resumeDecision (busy : Bool) (p n : Nat) (empty matchesRoot : Bool) :
    let code := resumeGate busy p n empty matchesRoot
    (code = 1 ↔ busy) ∧
    (code = 2 ↔ ¬busy ∧ n ≤ p) ∧
    (code = 3 ↔ ¬busy ∧ p < n ∧ empty) ∧
    (code = 4 ↔ ¬busy ∧ p < n ∧ ¬empty ∧ ¬matchesRoot) ∧
    (code = 0 ↔ ¬busy ∧ p < n ∧ ¬empty ∧ matchesRoot) := by
  by_cases order : p ≥ n <;> cases busy <;> cases empty <;> cases matchesRoot <;>
    simp [resumeGate,order,show (p < n) = ¬(p ≥ n) by apply propext; omega]

theorem pushDecision (n p : Nat) (empty : Bool) :
    let code := pushGate n p empty
    (code = 1 ↔ capacity ≤ n) ∧
    (code = 2 ↔ n < capacity ∧ empty) ∧
    (code = 3 ↔ n < capacity ∧ ¬empty ∧ p ≠ n) ∧
    (code = 0 ↔ n < capacity ∧ ¬empty ∧ p = n) := by
  by_cases room : n < capacity <;> by_cases pos : p = n <;> cases empty <;>
    simp [pushGate,canAppend,show (n ≥ capacity) = ¬(n < capacity) by apply propext; omega,room,pos]

abbrev Coins := State Nat

def selected (s : Coins) (sel : Option Nat) : Prop :=
  positions s.pending = sel.toList.map fun p => (p,p)

def busy (s : Coins) := !s.pending.isEmpty

def opened (K : Hash) (tag : List Nat) (s : Coins) (p : Nat) (path : Layer) : Coins :=
  {s with
    first := resumeOffsets s.count p s.first
    pending := [⟨p,p,path⟩]
    cached := some (prefixRoot K tag depth s)}

-- Equal root observations are sufficient for Rust to accept. The stronger
-- path invariant below is only propagated from actual saved siblings.
def resume (K : Hash) (tag : List Nat) (s : Coins) (p : Nat) (leaf : Digest) (path : Layer) :=
  let code := resumeGate (busy s) p s.count (same leaf (zero K tag 0))
    (same (rebuild K tag path depth 0 p leaf) (prefixRoot K tag depth s))
  (code,if code = 0 then opened K tag s p path else s)

structure Request where
  position : Nat
  leaf : Digest
  track : Bool

def extend (K : Hash) (tag : List Nat) (s : Coins) (r : Request) :=
  let fromEdge := if replace r.track (busy s) then forget s else s
  add K tag depth fromEdge r.leaf (if r.track then some r.position else none)

def push (K : Hash) (tag : List Nat) (s : Coins) (r : Request) :=
  let code := pushGate s.count r.position (same r.leaf (zero K tag 0))
  (code, if code = 0 then extend K tag s r else s)

variable {K : Hash} {tag : List Nat} {s : Coins} {a path : Layer} {p : Nat}
  {leaf : Digest} {r : Request} {sel : Option Nat}

theorem resumeAccept :
    (resume K tag s p leaf path).1 = 0 ↔ s.pending = [] ∧ p < s.count ∧ leaf ≠ zero K tag 0 ∧
    rebuild K tag path depth 0 p leaf = prefixRoot K tag depth s := by
  rw [resume, resumeDecision _ _ _ _ _ |>.2.2.2.2, sameOk, sameOk]
  simp [busy]

theorem resumeRefusal (bad : (resume K tag s p leaf path).1 ≠ 0) :
    (resume K tag s p leaf path).2 = s := if_neg bad

theorem resumeSuccess (ok : (resume K tag s p leaf path).1 = 0) :
    (resume K tag s p leaf path).2 = opened K tag s p path := if_pos ok

theorem resumeValid (v : Valid K tag depth s a) (ok : (resume K tag s p leaf path).1 = 0)
    (saved : Finished K tag path depth 0 p a) :
    Valid K tag depth (resume K tag s p leaf path).2 a ∧
    selected (resume K tag s p leaf path).2 (some p) := by
  obtain ⟨free,inside,_⟩ := resumeAccept.mp ok
  have small := v.bound
  rw [free] at small
  rw [resumeSuccess ok]
  refine ⟨⟨v.tree,v.present,?_,offsetBound small,?_⟩,rfl⟩
  · intro x eq
    exact (Option.some.inj eq).symm.trans (prefixCorrect v)
  · intro i row e
    simp only [opened,List.getElem?_singleton] at e
    split at e
    next zero =>
      subst i
      cases e
      exact ⟨inside,resumeMarks ..,ready saved _⟩
    · contradiction

theorem pushAccept : (push K tag s r).1 = 0 ↔
    s.count < capacity ∧ r.leaf ≠ zero K tag 0 ∧ r.position = s.count := by
  rw [push,pushDecision _ _ _ |>.2.2.2,sameOk]

theorem pushRefusal (bad : (push K tag s r).1 ≠ 0) : (push K tag s r).2 = s := if_neg bad

theorem pushSuccess (ok : (push K tag s r).1 = 0) : (push K tag s r).2 = extend K tag s r :=
  if_pos ok

theorem pushValid (v : Valid K tag depth s a) (ok : (push K tag s r).1 = 0) :
    let next := (push K tag s r).2
    Valid K tag depth next (patch a s.count r.leaf) ∧
    next.count = s.count + 1 ∧ next.cached = none ∧ r.position < 2^32 := by
  obtain ⟨room,present,order⟩ := pushAccept.mp ok
  rw [pushSuccess ok]
  unfold extend
  split
  · exact ⟨addValid (clearValid v) room present _,rfl,rfl,order.symm ▸ room⟩
  · exact ⟨addValid v room present _,rfl,rfl,order.symm ▸ room⟩

theorem pushSelect (prior : selected s sel) (ok : (push K tag s r).1 = 0) :
    selected (push K tag s r).2 (if r.track then some r.position else sel) := by
  obtain ⟨_,_,order⟩ := pushAccept.mp ok
  rw [pushSuccess ok,selected,extend,addOrder]
  cases tr : r.track
  · simpa [replace] using prior
  · cases b : busy s
    · have nil : s.pending = [] := by simpa [busy] using b
      simp [replace,positions,nil,order]
    · simp [replace,positions,forget,order]

end Ghost.StreamPaths

#print axioms Ghost.StreamPaths.sameOk
#print axioms Ghost.StreamPaths.resumeDecision
#print axioms Ghost.StreamPaths.pushDecision
#print axioms Ghost.StreamPaths.resumeAccept
#print axioms Ghost.StreamPaths.resumeRefusal
#print axioms Ghost.StreamPaths.resumeSuccess
#print axioms Ghost.StreamPaths.resumeValid
#print axioms Ghost.StreamPaths.pushAccept
#print axioms Ghost.StreamPaths.pushRefusal
#print axioms Ghost.StreamPaths.pushSuccess
#print axioms Ghost.StreamPaths.pushValid
#print axioms Ghost.StreamPaths.pushSelect
