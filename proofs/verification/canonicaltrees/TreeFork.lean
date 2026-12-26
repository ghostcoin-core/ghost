import TreeJournal

namespace Ghost.CanonicalTrees

structure Local where
  network : Option (Nat × Nat)
  checkpoint : Nat
  hash : Nat
  journal : List Connected
  current : Forest
  window : Nat

def genesis (hash size : Nat) : Local := ⟨none,0,hash,[],{},max size 1⟩

def tip (s : Local) :=
  (s.journal.getLast?.map (fun c => c.block.height)).getD s.checkpoint

def tipHash (s : Local) :=
  (s.journal.getLast?.map (fun c => c.block.hash)).getD s.hash

def hashAt (s : Local) (h : Nat) : Option Nat :=
  if h = s.checkpoint then some s.hash
  else if h < s.checkpoint+1 then none
  else s.journal[h-(s.checkpoint+1)]?.map fun c => c.block.hash

def networkOK (s : Local) (q : Proof) :=
  match s.network with
  | some n => q.network == n
  | none => q.network.1 == s.hash

def range (s : Local) (q : Proof) :=
  let low := lowBound s.checkpoint q.linked
  let high := highBound (tip s) q.tip
  (List.range' low (high+1-low)).reverse

def common (s : Local) (q : Proof) (h : Nat) :=
  (hashAt s h).isSome && hashAt s h == q.hashAt h

def ancestor (s : Local) (q : Proof) := (range s q).find? (common s q)

def shares (s : Local) (q : Proof) (h : Nat) : Prop :=
  s.checkpoint ≤ h ∧ q.linked ≤ h ∧ h ≤ tip s ∧ h ≤ q.tip ∧
    ∃ digest, hashAt s h = some digest ∧ q.hashAt h = some digest

theorem candidateIff : h ∈ range s q ↔
    s.checkpoint ≤ h ∧ q.linked ≤ h ∧ h ≤ tip s ∧ h ≤ q.tip := by
  simp only [range,List.mem_reverse,List.mem_range',lowBound,highBound,Nat.one_mul]
  constructor
  · rintro ⟨i,hi,eq⟩; omega
  intro bounds
  exact ⟨h - max s.checkpoint q.linked,by omega,by omega⟩

theorem commonIff : h ∈ range s q ∧ common s q h = true ↔ shares s q h := by
  cases a : hashAt s h <;> cases b : q.hashAt h <;> simp [common,candidateIff,a,b,shares,and_assoc] <;> grind

theorem noAncestor : ancestor s q = none ↔ ∀ h, ¬shares s q h := by
  simp only [ancestor,List.find?_eq_none,←commonIff,not_and]

theorem greatest (found : ancestor s q = some a) :
    shares s q a ∧ ∀ h, shares s q h → h ≤ a := by
  refine ⟨commonIff.mp ⟨List.mem_of_find?_eq_some found,List.find?_some found⟩,?_⟩
  intro h shared
  obtain ⟨mem,hit⟩ := commonIff.mpr shared
  obtain ⟨_,before,after,split,miss⟩ := List.find?_eq_some_iff_append.mp found
  have sorted : (range s q).Pairwise (· > ·) := by
    apply List.pairwise_reverse.mpr
    exact List.pairwise_lt_range' 1
  rw [split] at mem sorted
  rcases List.mem_append.mp mem with earlier | rest
  · have wrong := miss h earlier
    simp [hit] at wrong
  rcases List.mem_cons.mp rest with rfl | later
  · exact Nat.le_refl _
  exact Nat.le_of_lt ((List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 h later)

-- checked_add has distinct unavailable and zero outcomes.
def addWork (acc : Nat) : List Nat → Option Nat
  | [] => some acc
  | w::ws => if acc+w < 2^128 then addWork (acc+w) ws else none

theorem checkedWork (small : acc < 2^128) (ws : List Nat) :
    addWork acc ws = if acc + ws.sum < 2^128 then some (acc + ws.sum) else none := by
  induction ws generalizing acc with
  | nil => simp [addWork,small]
  | cons w ws ih =>
    rw [addWork,List.sum_cons,← Nat.add_assoc]
    split
    next ok => exact ih ok
    rw [if_neg (by omega)]

def disconnected (s : Local) (a : Nat) := s.journal.drop (a - s.checkpoint)
def oldWork (s : Local) (a : Nat) := (disconnected s a).map Connected.work
def newWork (q : Proof) (a : Nat) := (List.range' (a+1) (q.tip-a)).map q.workAt

def retain (ours theirs : List Nat) : Bool :=
  match addWork 0 theirs, addWork 0 ours with
  | some v, some w => keepOld v w
  | _,_ => true

theorem replaceIff : retain ours theirs = false ↔
    ours.sum < 2^128 ∧ theirs.sum < 2^128 ∧ ours.sum < theirs.sum := by
  simp only [retain,checkedWork (by decide : 0 < 2^128),Nat.zero_add]
  by_cases a : ours.sum < 2^128 <;> by_cases b : theirs.sum < 2^128 <;>
    simp [a,b,keepOld] <;> omega

def heights (xs : List Connected) := xs.map fun c => c.block.height

def inOrder (a top : Nat) (bs : List Block) :=
  sameCount bs.length (top-a) && bs.map Block.height == List.range' (a+1) bs.length

theorem orderedIff : inOrder a top bs = true ↔
    bs.length = top-a ∧ bs.map Block.height = List.range' (a+1) (top-a) := by
  simp [inOrder,sameCount]
  grind

inductive Decision where
  | network | tooDeep | noCommon | unchanged
  | kept (atHeight : Nat)
  | blocks (fromHeight toHeight : Nat)
  | attach (atHeight : Nat)
  deriving DecidableEq

def consider (s : Local) (q : Proof) (bs : List Block) (a : Nat) : Decision :=
  if a = q.tip then
    if bs.isEmpty then .unchanged else .blocks (a+1) a
  else if a - s.checkpoint < s.journal.length && retain (oldWork s a) (newWork q a) then .kept a
  else if !inOrder a q.tip bs then .blocks (a+1) q.tip
  else .attach a

def select (s : Local) (q : Proof) (bs : List Block) : Decision :=
  if !networkOK s q then .network
  else match ancestor s q with
  | none => if q.linked ≤ s.checkpoint && s.checkpoint ≤ q.tip then .tooDeep else .noCommon
  | some a => consider s q bs a

theorem attachIff : select s q bs = .attach a ↔
    networkOK s q = true ∧ ancestor s q = some a ∧ a ≠ q.tip ∧
    (a - s.checkpoint < s.journal.length → retain (oldWork s a) (newWork q a) = false) ∧
    inOrder a q.tip bs = true := by
  cases net : networkOK s q with
  | false => simp [select,net]
  | true =>
    cases commonHeight : ancestor s q with
    | none => simp [select,net,commonHeight]; split <;> simp
    | some h =>
      simp only [select,net,commonHeight,Bool.not_true,Bool.false_eq_true,if_false,
        true_and,Option.some.injEq,consider]
      grind

theorem losingBranch (net : networkOK s q = true) (found : ancestor s q = some a)
    (ahead : a ≠ q.tip) (changed : a - s.checkpoint < s.journal.length)
    (lost : retain (oldWork s a) (newWork q a) = true) (bs : List Block) :
    select s q bs = .kept a := by
  simp [select,net,found,consider,ahead,changed,lost]

theorem rejectedSplit (net : networkOK s q = true) (unlinked : ∀ h, ¬shares s q h) (bs : List Block) :
    select s q bs = if q.linked ≤ s.checkpoint ∧ s.checkpoint ≤ q.tip then .tooDeep else .noCommon := by
  simp [select,net,noAncestor.mpr unlinked]

#print axioms candidateIff
#print axioms commonIff
#print axioms noAncestor
#print axioms greatest
#print axioms checkedWork
#print axioms replaceIff
#print axioms orderedIff
#print axioms attachIff
#print axioms losingBranch
#print axioms rejectedSplit

end Ghost.CanonicalTrees
