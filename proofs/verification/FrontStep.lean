import Change

/- Project the node's frontier loops, low bit first. Each step consumes
   the current bit of the count and passes the remaining bits upward. -/
namespace Ghost.Opening
namespace Frontier

abbrev Layer := Nat → Digest

def join (K : Hash) (tag : List Nat) (l : Nat) (left right : Digest) :=
  K (tag ++ [l] ++ (digestList left ++ digestList right))

def zero (K : Hash) (tag : List Nat) : Nat → Digest
  | 0 => K nodeEmpty
  | l+1 => join K tag l (zero K tag l) (zero K tag l)

def patch (s : Layer) (i : Nat) (v : Digest) : Layer :=
  fun j => if j = i then v else s j

structure Front where
  slots : Layer
  finalRoot : Digest

def blank : Front := ⟨fun _ _ => 0, fun _ => 0⟩

def append (K : Hash) (tag : List Nat) (f : Front) :
    Nat → Nat → Nat → Digest → Front
  | 0, _, _, cur => { f with finalRoot := cur }
  | h+1, l, n, cur =>
    if n % 2 = 0 then { f with slots := patch f.slots l cur }
    else append K tag f h (l+1) (n/2) (join K tag l (f.slots l) cur)

def climb (K : Hash) (tag : List Nat) (f : Front) :
    Nat → Nat → Nat → Digest → Digest
  | 0, _, _, cur => cur
  | h+1, l, n, cur =>
    let up := if n % 2 = 1 then join K tag l (f.slots l) cur
      else join K tag l cur (zero K tag l)
    climb K tag f h (l+1) (n/2) up

def root (K : Hash) (tag : List Nat) (f : Front) (h n : Nat) :=
  if n = 2^h then f.finalRoot else climb K tag f h 0 n (zero K tag 0)

structure Tree where
  number : Nat
  count : Nat
  lastFilled : Nat
  front : Front

def capacity := 2^nodeDepth

def Tree.next (s : Tree) : Location :=
  if s.count = capacity then ⟨s.number+1,0⟩ else ⟨s.number,s.count⟩

def Tree.space (s : Tree) (height : Nat) : Bool :=
  if s.count = capacity ∧ (s.lastFilled = height ∨ s.number = 2^64-1) then false
  else decide (s.next.tree ≤ 255 ∧ s.next.global ≤ nodeMaxGlobalPosition)

def Tree.apply (s : Tree) (K : Hash) (tag : List Nat) (height : Nat) (v : Digest) : Tree :=
  let old := if s.count = capacity then blank else s.front
  let n := s.next.position
  let up := append K tag old nodeDepth 0 n v
  ⟨s.next.tree,n+1,if n+1 = capacity then height else s.lastFilled,up⟩

def Tree.head (s : Tree) (K : Hash) (tag : List Nat) :=
  root K tag s.front nodeDepth s.count

-- This projects the successful-load path. An actual append also requires
-- a valid kind and tag, successful planning and all surrounding checks.
def Tree.accepts (s : Tree) (height : Nat) (v : Digest) :=
  s.count ≤ capacity ∧ s.space height = true ∧ ∃ i, v i ≠ 0

end Frontier

end Ghost.Opening
