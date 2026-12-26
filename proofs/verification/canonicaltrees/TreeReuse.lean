import TreeRoute

namespace Ghost.CanonicalTrees

-- Only the coin tree's observation is reused. Its value depends on the
-- ordered commitments independently of any added marker or lookup data.
def coinOnly (q : Proof) : Prop :=
  ∀ s t, s.coins = t.coins → (q.actual s).coin = (q.actual t).coin

def currentRoot (q : Proof) (s : Forest) (prior : Option Nat) : Prop :=
  ∀ r, prior = some r → r = (q.actual s).coin

def compared (q : Proof) (b : Block) (prior : Option Nat) (t : Forest) : Roots :=
  let previous := prior.filter (fun _ => reusable b.leaves.length)
  {q.actual t with coin := previous.getD (q.actual t).coin}

def cachedCheck (q : Proof) (s : Forest) (b : Block) (prior : Option Nat) :=
  check {q with actual := compared q b prior} s b

def advanceRoot (q : Proof) (b : Block) :=
  (q.rootsAt b.height).map Roots.coin

def cachedRun (q : Proof) (s : Forest) (prior : Option Nat) : List Block → Run
  | [] => ⟨s,[],none⟩
  | b::bs =>
    let w := cachedCheck q s b prior
    match w.error with
    | some e => ⟨w.state,[],some (b.height,e)⟩
    | none =>
      let tail := cachedRun q w.state (advanceRoot q b) bs
      {tail with entries := entry s b (q.workAt b.height) :: tail.entries}

def cachedFollow := usingRunner (fun q s => cachedRun q s none)

variable {q : Proof} {s : Forest} {b : Block} {prior : Option Nat}

theorem sameCommitments (ok : (applyBlock s b).error = none) (quiet : reusable b.leaves.length = true) :
    (applyBlock s b).state.coins = s.coins := by
  simp [reusable] at quiet
  rw [(applySuccess ok).2.2]
  simp [expanded,pairs,quiet]

theorem comparedExactly (stable : coinOnly q) (valid : currentRoot q s prior)
    (ok : (applyBlock s b).error = none) :
    compared q b prior (applyBlock s b).state = q.actual (applyBlock s b).state := by
  cases prior with
  | none => rfl
  | some r =>
    cases quiet : reusable b.leaves.length with
    | false => simp [compared,Option.filter,quiet]
    | true =>
      have eq := (valid r rfl).trans (stable _ _ (sameCommitments ok quiet)).symm
      simp [compared,Option.filter,quiet,eq]

theorem sameCheck (stable : coinOnly q) (valid : currentRoot q s prior) (b : Block) :
    cachedCheck q s b prior = check q s b := by
  cases written : (applyBlock s b).error with
  | none => simp only [cachedCheck,check,comparedExactly stable valid written]
  | some fault => simp [cachedCheck,check,written]

theorem checkedRootValid (ok : (check q s b).error = none) :
    currentRoot q (check q s b).state (advanceRoot q b) := by
  obtain ⟨_,r,header,_,_,roots⟩ := blockIff.mp ok
  intro supplied hit
  simp [advanceRoot,header] at hit
  rw [← hit,(acceptedState ok).1]
  exact (rootIff.mp roots).1.symm

theorem sameRun (stable : coinOnly q) (valid : currentRoot q s prior) (bs : List Block) :
    cachedRun q s prior bs = run q s bs := by
  induction bs generalizing s prior with
  | nil => rfl
  | cons b bs ih =>
    rw [cachedRun,run,sameCheck stable valid b]
    dsimp only
    cases e : (check q s b).error with
    | some err => rfl
    | none => simp only [ih (checkedRootValid e)]

-- Fresh state at the start of each call, including after any rewind.
-- Run equality includes the exact partial write before rollback, the first
-- failing height and reason, and the entries before checkpoint filtering.
theorem identicalFollow (stable : coinOnly q) (old : Local) (bs : List Block) :
    cachedFollow old q bs = follow old q bs := by
  have fresh (base : Forest) : currentRoot q base none := by simp [currentRoot]
  simp only [cachedFollow,follow,usingRunner,sameRun stable (fresh _)]

-- Instantiate the stability premise with actual frontier replay for
-- any fixed interpretation of commitment and root labels.
open Ghost.Opening

def rebuildEdge (K : Hash) (tag : List Nat) (leaf : Nat → Digest) (rows : Forest) : Edge :=
  pushAll K tag (emptyEdge 0) ((rows.coins.map Prod.snd).map leaf)

theorem appendEdge (ok : (applyBlock s b).error = none) (K tag leaf) :
    rebuildEdge K tag leaf (applyBlock s b).state =
      pushAll K tag (rebuildEdge K tag leaf s) (b.leaves.map leaf) := by
  obtain ⟨_,size,written⟩ := applySuccess ok
  simp [sized] at size
  rw [written,rebuildEdge,expanded]
  dsimp only
  rw [List.map_append,pairs,List.map_snd_zip (by omega),List.map_append,
     pushAll,List.foldl_append]
  rfl

theorem followWithFrontier (K tag leaf) (encode : Digest → Nat)
    (reads : ∀ f, (q.actual f).coin = encode (readRootAt K tag (rebuildEdge K tag leaf f)))
    (old : Local) (bs : List Block) :
    cachedFollow old q bs = follow old q bs := by
  apply identicalFollow
  intro x y same
  rw [reads,reads,rebuildEdge,rebuildEdge,same]

-- Count root evaluations when all the requested blocks reach the root
-- comparison. Carries during insertion remain separate.
def evaluations (warm : Bool) : List Block → Nat
  | [] => 0
  | b::bs => (if warm && reusable b.leaves.length then 0 else 1) + evaluations true bs

theorem warmCost (bs : List Block) :
    evaluations true bs = (bs.filter (fun b => !b.leaves.isEmpty)).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases e : b.leaves <;> simp [evaluations,ih,e,reusable,Nat.add_comm]

theorem freshCost (b : Block) (bs : List Block) :
    evaluations false (b::bs) = 1 + (bs.filter (fun x => !x.leaves.isEmpty)).length := by
  simp [evaluations,warmCost]

theorem neverMore (bs : List Block) : evaluations false bs ≤ bs.length := by
  cases bs with
  | nil => exact Nat.le_refl _
  | cons b bs =>
    rw [freshCost,List.length_cons,Nat.add_comm]
    exact Nat.add_le_add_right (List.length_filter_le _ _) _

#print axioms sameCommitments
#print axioms comparedExactly
#print axioms sameCheck
#print axioms checkedRootValid
#print axioms sameRun
#print axioms identicalFollow
#print axioms appendEdge
#print axioms followWithFrontier
#print axioms warmCost
#print axioms freshCost
#print axioms neverMore

end Ghost.CanonicalTrees
