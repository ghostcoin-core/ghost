import ExtractedTree

namespace Ghost.CanonicalTrees
open Ghost.Opening Ghost.Opening.Frontier

-- CoinFrontier has an optional completed root. Its flag is separate
-- from the carried value. Stale slots at unset bits are immaterial.
structure Edge where
  tree : Nat
  count : Nat
  front : Front
  full : Bool

def emptyEdge (tree : Nat) : Edge := ⟨tree,0,blank,false⟩
def global (s : Edge) := s.tree * capacity + s.count
def prepare (s : Edge) := if fill s.count then emptyEdge (s.tree + 1) else s

def push (K : Hash) (tag : List Nat) (s : Edge) (v : Digest) : Edge :=
  let b := prepare s
  ⟨b.tree,b.count+1,pushLoop K tag b.front b.count depth 0 v,
    decide (carries depth b.count = depth)⟩

def readRootAt (K : Hash) (tag : List Nat) (s : Edge) : Digest :=
  if s.full then s.front.finalRoot else rootLoop K tag s.front s.count depth 0 (zero K tag 0)

structure Valid (K : Hash) (tag : List Nat) (s : Edge) (a : Layer) : Prop where
  flag : s.full = true ↔ s.count = capacity
  tree : Correct K tag depth s.count s.front a

def initialLayer (K : Hash) (tag : List Nat) : Layer := fun _ => zero K tag 0

def updateLayer (K : Hash) (tag : List Nat) (s : Edge) (a : Layer) (v : Digest) : Layer :=
  let base := if fill s.count then initialLayer K tag else a
  patch base (prepare s).count v

variable {K : Hash} {tag : List Nat} {s : Edge} {a : Layer}

theorem emptyValid (K tag number) : Valid K tag (emptyEdge number) (initialLayer K tag) := by
  exact ⟨by simp [emptyEdge,capacity],⟨Nat.zero_le _,start ..,fun _ _ => rfl⟩⟩

theorem depthAgrees : capacity = 2^depth ∧ depth = nodeDepth := ⟨rfl,rfl⟩

theorem room (valid : Valid K tag s a) : (prepare s).count < capacity := by
  have fits : s.count ≤ capacity := valid.tree.fits
  by_cases h : s.count = capacity
  · simp [prepare,fill,h,emptyEdge,capacity]
  simpa [prepare,fill,h] using Nat.lt_of_le_of_ne fits h

theorem advanceEdge (K tag s v) : global (push K tag s v) = global s + 1 := by
  simp only [global,push,prepare,fill,decide_eq_true_eq]
  split
  next eq => simp [emptyEdge,eq,Nat.add_mul]
  omega

theorem rolled (eq : s.count = capacity) (v : Digest) :
    (push K tag s v).tree = s.tree+1 ∧ (push K tag s v).count = 1 ∧
    updateLayer K tag s a v = patch (initialLayer K tag) 0 v := by
  simp [push,prepare,updateLayer,emptyEdge,fill,eq]

theorem pushValid (valid : Valid K tag s a) (v : Digest) :
    Valid K tag (push K tag s v) (updateLayer K tag s a v) := by
  have small : (prepare s).count < 2^depth := room valid
  constructor
  · simp only [push,decide_eq_true_eq]
    exact exitsFull small
  have base : Correct K tag depth (prepare s).count (prepare s).front
      (if fill s.count then initialLayer K tag else a) := by
    unfold prepare
    split
    · exact (emptyValid K tag _).tree
    exact valid.tree
  simp only [push,updateLayer,pushLoopMatches,Nat.pow_zero,Nat.div_one]
  exact extended base small v

theorem rootAgreement (valid : Valid K tag s a) :
    readRootAt K tag s = levels K tag 0 a depth 0 := by
  refine Eq.trans (b := root K tag s.front depth s.count) ?_ (readRoot valid.tree)
  simp only [readRootAt,root,rootLoopMatches,Nat.pow_zero,Nat.div_one,valid.flag,depthAgrees.1]

def pushAll (K : Hash) (tag : List Nat) (s : Edge) (vs : List Digest) := vs.foldl (push K tag) s

theorem foldCount (step : α → β → α) (count : α → Nat)
    (advance : ∀ s v, count (step s v) = count s + 1) (s : α) (vs : List β) :
    count (vs.foldl step s) = count s + vs.length := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    rw [List.foldl_cons,ih,advance,List.length_cons]
    omega

theorem advanceAll (K tag s vs) :
    global (pushAll K tag s vs) = global s + vs.length :=
  foldCount (push K tag) global (advanceEdge K tag) s vs

theorem allValid (valid : Valid K tag s a) (vs : List Digest) :
    ∃ layer, Valid K tag (pushAll K tag s vs) layer ∧
      readRootAt K tag (pushAll K tag s vs) = levels K tag 0 layer depth 0 := by
  induction vs generalizing s a with
  | nil => exact ⟨a,valid,rootAgreement valid⟩
  | cons v vs ih => exact ih (pushValid valid v)

-- A previously checked coin root is reusable inside a batch only on
-- steps with no further coin leaves. The claimed root still has to match.
def checkedRoot (K tag) (s : Edge) (vs : List Digest) (prior : Option Digest) :=
  if reusable vs.length then prior.getD (readRootAt K tag s)
  else readRootAt K tag (pushAll K tag s vs)

theorem reuseCorrect (K tag s vs prior)
    (same : ∀ r, prior = some r → r = readRootAt K tag s) :
    checkedRoot K tag s vs prior = readRootAt K tag (pushAll K tag s vs) := by
  cases vs with
  | cons v vs => rfl
  | nil =>
    cases prior with
    | none => rfl
    | some r => exact same r rfl

theorem carryBound {n count : Nat} (small : n + count ≤ capacity) :
    carryWork depth n count ≤ count + 32 := boundedWork (h := depth) small

#print axioms emptyValid
#print axioms depthAgrees
#print axioms room
#print axioms advanceEdge
#print axioms rolled
#print axioms pushValid
#print axioms rootAgreement
#print axioms foldCount
#print axioms advanceAll
#print axioms allValid
#print axioms reuseCorrect
#print axioms carryBound

end Ghost.CanonicalTrees
