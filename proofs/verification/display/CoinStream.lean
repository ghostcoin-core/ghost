import CoinHistory

namespace Ghost.Display

/-- One more count than there are positions representable in a word.
    The all-ones global position is reserved. -/
structure CoinCursor where
  tree : Nat
  count : Nat
  deriving DecidableEq

def nextLeaf (c : CoinCursor) := c.tree * 2^32 + c.count
def leafIndex (x : CoinEvent) := x.appended.tree * 2^32 + x.appended.position

def appendRows (c : CoinCursor) : List CoinEvent → Option CoinCursor
  | [] => some c
  | a :: more =>
    if a.appended.tree = c.tree ∧ a.appended.position = c.count ∧
        c.count < 2^32 ∧ leafIndex a < 2^40 - 1
    then appendRows ⟨c.tree,c.count+1⟩ more else none

-- Only the first append of a later block advances to another tree.
def beginBlock (c : CoinCursor) (entries : List CoinEvent) :=
  if c.count = 2^32 ∧ entries ≠ [] then CoinCursor.mk (c.tree+1) 0 else c

def readBlocks (c : CoinCursor) : List (List CoinEvent) → Option CoinCursor
  | [] => some c
  | block :: more => match appendRows (beginBlock c block) block with
    | none => none
    | some d => readBlocks d more

private theorem oneBlock {c d : CoinCursor} {xs : List CoinEvent}
    (range : c.count ≤ 2^32 ∧ nextLeaf c ≤ 2^40 - 1)
    (ok : appendRows c xs = some d) :
    d.count ≤ 2^32 ∧ nextLeaf d ≤ 2^40 - 1 ∧
    nextLeaf d = nextLeaf c + xs.length ∧
    xs.map leafIndex = List.range' (nextLeaf c) xs.length := by
  induction xs generalizing c with
  | nil =>
    simp only [appendRows, Option.some.injEq] at ok
    subst c
    exact ⟨range.1, range.2, by simp, by simp⟩
  | cons a xs ih =>
    simp only [appendRows] at ok
    split at ok
    · rename_i place
      obtain ⟨tree,pos,cap,allowed⟩ := place
      have first : leafIndex a = nextLeaf c := by simp [leafIndex,nextLeaf,tree,pos]
      rw [first] at allowed
      have advance : nextLeaf ⟨c.tree,c.count+1⟩ = nextLeaf c + 1 := by
        simp [nextLeaf,Nat.add_assoc]
      obtain ⟨bound,final,step,slots⟩ := ih (c := ⟨c.tree,c.count+1⟩) ⟨cap, by rw [advance]; omega⟩ ok
      rw [advance] at step slots
      refine ⟨bound,final,?_,?_⟩
      · rw [List.length_cons]
        omega
      · rw [List.length_cons,List.range'_succ,List.map_cons,first,slots]
    · contradiction

/-- No lost or duplicate position across arbitrary block boundaries,
    including a run of quiet blocks after the last leaf of a full tree.
    The global counter stays representable and never appends the sentinel. -/
theorem streamPositions {c d : CoinCursor} {blocks : List (List CoinEvent)}
    (range : c.count ≤ 2^32 ∧ nextLeaf c ≤ 2^40 - 1)
    (ok : readBlocks c blocks = some d) :
    d.count ≤ 2^32 ∧ nextLeaf d ≤ 2^40 - 1 ∧
    nextLeaf d = nextLeaf c + blocks.flatten.length ∧
    blocks.flatten.map leafIndex = List.range' (nextLeaf c) blocks.flatten.length := by
  induction blocks generalizing c with
  | nil =>
    simp only [readBlocks,Option.some.injEq] at ok
    subst c
    exact ⟨range.1,range.2,by simp,by simp⟩
  | cons b bs ih =>
    have same : nextLeaf (beginBlock c b) = nextLeaf c := by
      unfold beginBlock
      split
      · rename_i turn
        simp [nextLeaf,turn.1,Nat.add_mul]
      · rfl
    have size : (beginBlock c b).count ≤ 2^32 := by
      unfold beginBlock
      split
      · exact Nat.zero_le _
      · exact range.1
    simp only [readBlocks] at ok
    split at ok
    · contradiction
    · rename_i mid accepted
      obtain ⟨bound,last,length,head⟩ := oneBlock (c := beginBlock c b) ⟨size, by rw [same]; exact range.2⟩ accepted
      obtain ⟨maximal,final,endAt,tail⟩ := ih (c := mid) ⟨bound,last⟩ ok
      rw [same] at length head
      rw [length] at endAt tail
      rw [List.flatten_cons,List.length_append,List.map_append,head,tail]
      refine ⟨maximal,final,by omega,?_⟩
      simp

/-- A digest queue fixes both the order and the boundaries of the
    checked batches. The controller can consume an arbitrary prefix
    before a pause. Only an empty queue permits a completed scan. -/
def consumeFrames (digest : List CoinHeader → Nat) :
    List Nat → List (List CoinHeader) → Option (List Nat)
  | pending, [] => some pending
  | [], _ :: _ => none
  | first :: pending, chunk :: rest =>
    if digest chunk = first then consumeFrames digest pending rest else none

private theorem consumed {digest : List CoinHeader → Nat}
    {before after : List Nat} {chunks : List (List CoinHeader)}
    (ok : consumeFrames digest before chunks = some after) :
    before = chunks.map digest ++ after := by
  induction chunks generalizing before with
  | nil => simpa [consumeFrames] using ok
  | cons x xs ih =>
    cases before with
    | nil => contradiction
    | cons h hs =>
      simp only [consumeFrames] at ok
      split at ok
      · rename_i eq
        rw [List.map_cons,eq,List.cons_append,← ih ok]
      · contradiction

/-- Under binding of verified frame identifiers, a successful replay
    takes exactly the selected branch's receipt sequence to note opening.
    This includes batches separated by a pause, with no unconsumed tail. -/
theorem sealedCoinHistory {e : CoinEvidence} {history : CoinHeader → List CoinEvent}
    {onChain : CoinHeader → Prop} (valid : ValidCoins e onChain history)
    {digest : List CoinHeader → Nat} {labels : Nat → List CoinHeader}
    {anchor tip : CoinHeader} {hs : List CoinHeader} {out : List CoinEvent}
    {verified first second : List (List CoinHeader)} {pending : List Nat}
    (binding : ∀ x ∈ verified ++ (first ++ second), labels (digest x) = x)
    (trusted : onChain tip) (checked : restoreCoins e anchor hs = some (tip, out))
    (covered : verified.flatten = anchor :: hs)
    (left : consumeFrames digest (verified.map digest) first = some pending)
    (right : consumeFrames digest pending second = some []) :
    first ++ second = verified ∧
    (first ++ second).flatten = anchor :: hs ∧ out = history tip ∧
    ∀ h ∈ (first ++ second).flatten, onChain h ∧ e.markerRoot (history h) = h.roots.2.2 := by
  have a := consumed left
  have b := consumed right
  rw [List.append_nil] at b
  rw [b, ← List.map_append] at a
  have originals : (verified.map digest).map labels = verified := by
    rw [List.map_map]
    exact ((List.map_inj_left (g := id) (f := labels ∘ digest) (l := verified)).mpr fun x mem =>
      binding x (List.mem_append_left _ mem)).trans (List.map_id _)
  have replay : ((first ++ second).map digest).map labels = first ++ second := by
    rw [List.map_map]
    exact ((List.map_inj_left (g := id) (f := labels ∘ digest) (l := first ++ second)).mpr fun x mem =>
      binding x (List.mem_append_right _ mem)).trans (List.map_id _)
  have equal : first ++ second = verified :=
    replay.symm.trans ((congrArg (List.map labels) a.symm).trans originals)
  rw [equal, covered]
  exact ⟨rfl, rfl, receiptHistory valid trusted checked⟩

/-- Local openings appear in verified append order. Eligibility means
    that the containing tree has closed, or that the coin is covered by
    the selected settled root of the current tree. -/
structure MatchRow where
  place : Nat
  spent : Bool
  eligible : Bool
  deriving DecidableEq

def usable (m : MatchRow) := if m.eligible then some m.place else none

def choosePath (old : Option Nat) (m : MatchRow) :=
  if m.spent then old else usable m

def updatePath (old : Option Nat) (page : List MatchRow) :=
  page.foldl choosePath old

-- The unspent rows may be many. Keep exactly the candidate selected by
-- the last such row, including the case where it is still too recent.
private theorem lastCandidate (rows : List MatchRow) (old : Option Nat) :
    updatePath old rows =
      match (rows.filter (fun m => !m.spent)).getLast? with
      | none => old
      | some m => usable m := by
  induction rows generalizing old with
  | nil => rfl
  | cons x xs ih =>
    change updatePath (choosePath old x) xs = _
    rw [ih]
    cases spent : x.spent <;>
      cases rest : xs.filter (fun m => !m.spent) <;>
      simp [spent,rest,choosePath]
    rw [List.getLast?_eq_some_getLast (by simp)]

/-- The streaming selection is independent of batch boundaries and
    empty pages. It agrees with filtering all unspent matches, selecting
    the last one first, and only then checking its eligibility. -/
theorem latestCoinPath (pages : List (List MatchRow)) :
    pages.foldl updatePath none =
      ((pages.flatten.filter (fun m => !m.spent)).getLast?).bind usable := by
  have fuse (old : Option Nat) :
      pages.foldl updatePath old = updatePath old pages.flatten := by
    induction pages generalizing old with
    | nil => rfl
    | cons xs ys ih =>
      rw [List.foldl_cons, ih]
      simp [updatePath,List.foldl_append]
  rw [fuse, lastCandidate]
  cases (pages.flatten.filter (fun m => !m.spent)).getLast? <;> rfl


end Ghost.Display

#print axioms Ghost.Display.streamPositions
#print axioms Ghost.Display.sealedCoinHistory
#print axioms Ghost.Display.latestCoinPath
