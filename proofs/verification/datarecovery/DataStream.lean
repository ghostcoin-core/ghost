import DataRecord

namespace Ghost.DataRecovery
open Ghost.Recovery

-- The input labels denote either a foreign note, an authenticated record
-- or a decoder error. RecoveredNote.scan checks authenticated fields.
inductive Decode where
  | foreign
  | malformed
  | opened (data : Decoded)
  deriving DecidableEq

structure Entry where
  tree : Nat
  position : Nat
  leaf : Leaf
  nonempty : Bool
  decode : Decode
  deriving DecidableEq

inductive Event where
  | append (item : Entry)
  | spend (marker purpose : Nat)
  | bad
  deriving DecidableEq

-- After read_receipt has decoded a log addressed to DATA_TREE_ACCOUNT.
-- Tag comparison, field values and the byte count come from the decoder.
inductive Topics where
  | commit (item : Entry)
  | reveal (marker : Nat)
  | other

def dataLog (success : Bool) (tags : Topics) (size first : Nat) : Event :=
  if !success then .bad else
  match tags with
  | .commit x => if size = commitSize then .append x else .bad
  | .reveal m =>
    if size = spendSize then
      if first = revealCode then .spend m 1
      else if first = revokeCode then .spend m 2 else .bad
    else .bad
  | .other => .bad

theorem appendIff : dataLog ok topics n b = .append item ↔
    ok = true ∧ topics = .commit item ∧ n = 436 := by
  cases ok <;> cases topics <;> simp [dataLog,commitSize] <;> grind

theorem spendIff : dataLog ok topics n b = .spend m p ↔
    ok = true ∧ topics = .reveal m ∧ n = 21 ∧ b = p ∧ (p = 1 ∨ p = 2) := by
  cases ok <;> cases topics <;>
    simp [dataLog,spendSize,revealCode,revokeCode] <;> grind

inductive NoteFault where
  | missingSalt | malformed | invalid | mismatch | conflict
  deriving DecidableEq

structure Scan where
  cursor : Option (Nat × Nat) := some (0,0)
  lastHeight : Nat := 0
  count : Nat := 0
  prior : Prior := fun _ => none
  items : List Opening := []
  pending : Option NoteFault := none

def remember (s : Scan) (d : Decoded) : Prior :=
  fun k => if k = d.marker then some (d.rebuilt,d.note.length) else s.prior k

def openedItem (x : Entry) (d : Decoded) : Opening :=
  ⟨d.rebuilt,d.note.length,x.position,d.marker⟩

def tryNote (s : Scan) (x : Entry) : Scan :=
  if x.leaf.salt.isNone then {s with pending := some .missingSalt}
  else match x.decode with
  | .foreign => s
  | .malformed => {s with pending := some .malformed}
  | .opened d =>
    match scan s.prior x.leaf (some d) with
    | .malformed => {s with pending := some .invalid}
    | .mismatch => {s with pending := some .mismatch}
    | .conflict => {s with pending := some .conflict, prior := remember s d}
    | .skip => s
    | .found => {s with prior := remember s d, items := s.items ++ [openedItem x d]}

theorem appendNote (s : Scan) (x : Entry) (d : Decoded) (decoded : x.decode = .opened d) :
    (tryNote s x).items = s.items ++ [openedItem x d] ↔
    correct x.leaf d ∧ s.prior d.marker = none := by
  rw [← acceptIff]
  cases salt : x.leaf.salt with
  | none => simp [tryNote,salt,scan]
  | some salt =>
    cases choice : scan s.prior x.leaf (some d) <;> simp [tryNote,decoded,salt,choice]

theorem conflictsDeferred (s : Scan) (x : Entry) (d : Decoded) (decoded : x.decode = .opened d)
    (valid : correct x.leaf d) (prior : s.prior d.marker = some (c,n))
    (diff : c ≠ d.rebuilt ∨ n ≠ d.note.length) :
    (tryNote s x).pending = some .conflict ∧ (tryNote s x).items = s.items := by
  have salt := valid.2.2.2.2.1
  simp [tryNote,decoded,salt,conflict valid prior diff]

def advance (tree pos : Nat) : Option (Nat × Nat) :=
  if pos+1 < 2^32 then some (tree,pos+1)
  else if tree+1 < 2^32 then some (tree+1,0) else none

def sequenceOK (s : Scan) (height : Nat) (x : Entry) : Bool :=
  s.cursor == some (x.tree,x.position) && !(x.position == 0 && s.lastHeight == height)

def resetTree (s : Scan) (inside : Bool) (x : Entry) : Scan :=
  if restart x.tree x.position then
    {s with count := 0, prior := fun _ => none, items := [],
            pending := if inside then none else s.pending}
  else s

def appendEntry (s : Scan) (height target : Nat) (x : Entry) : Option Scan :=
  if !sequenceOK s height x then none else
  let inside := through height target
  let base := resetTree s inside x
  if !x.nonempty || base.count ≥ 2^32 || base.count ≠ x.position then none else
  let out := if inside && base.pending.isNone then tryNote base x else base
  some {out with cursor := advance x.tree x.position, lastHeight := height, count := base.count+1}

theorem acceptedLeaf (s : Scan) (h target : Nat) (x : Entry) :
    (appendEntry s h target x).isSome = true ↔
    s.cursor = some (x.tree,x.position) ∧ (x.position ≠ 0 ∨ h ≠ s.lastHeight) ∧
    x.nonempty = true ∧ x.position < 2^32 ∧
    (resetTree s (through h target) x).count = x.position := by
  simp [appendEntry,sequenceOK]
  grind

theorem publicSuffix (ok : appendEntry s h target x = some t) (recent : target < h) :
    t.pending = s.pending ∧ t.count = x.position+1 ∧
    t.items = (if restart x.tree x.position then [] else s.items) := by
  have bound : through h target = false := by simp [through,recent]
  simp only [appendEntry,bound,Bool.false_and,Bool.false_eq_true,if_false] at ok
  unfold resetTree at *
  split at ok <;> simp_all <;> grind

theorem deferredUntilReset (ok : appendEntry s h target x = some t)
    (pending : s.pending = some e) (keep : restart x.tree x.position = false) :
    t.pending = some e ∧ t.items = s.items ∧ t.count = x.position+1 := by
  simp [appendEntry,resetTree,keep,pending] at ok
  grind

theorem selectedReset (h : through height target = true) (roll : restart x.tree x.position = true)
    (ok : appendEntry s height target x = some t) :
    t.items = (tryNote {} x).items ∧ t.pending = (tryNote {} x).pending := by
  simp only [appendEntry,h,resetTree,roll,if_true,Option.isNone_none,Bool.true_and] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  cases ok
  simp only [tryNote]
  split
  · exact ⟨rfl,rfl⟩
  split
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  split <;> exact ⟨rfl,rfl⟩

def entries : List Event → Spends
  | [] => []
  | .spend m p :: xs => (m,p) :: entries xs
  | _ :: xs => entries xs

-- Keep the exact ordered spend callbacks before a public read error.
-- A private failure returns a pending error and is not a public stop.
def readBatch (h target : Nat) (s : Scan) : List Event → Option Scan × Spends
  | [] => (some s,[])
  | .bad :: _ => (none,[])
  | .spend m p :: xs =>
    let result := readBatch h target s xs
    (result.1, (m,p) :: result.2)
  | .append x :: xs =>
    match appendEntry s h target x with
    | none => (none,[])
    | some t => readBatch h target t xs

theorem allCallbacks {events : List Event}
    (ok : (readBatch h target s events).1 = some t) :
    (readBatch h target s events).2 = entries events := by
  induction events generalizing s with
  | nil => rfl
  | cons event rest ih =>
    cases event with
    | bad => contradiction
    | spend m p => simp only [readBatch,entries,ih ok]
    | append x =>
      cases e : appendEntry s h target x <;> simp only [readBatch,e,entries] at ok ⊢
      · contradiction
      exact ih ok

theorem ignoredAfterFreeze {events : List Event}
    (ok : (readBatch h target s events).1 = some t) (late : target < h)
    (empty : s.items = []) : t.items = [] ∧ t.pending = s.pending := by
  induction events generalizing s with
  | nil => cases ok; exact ⟨empty,rfl⟩
  | cons event rest ih =>
    cases event with
    | bad => contradiction
    | spend m p => exact ih ok empty
    | append x =>
      cases e : appendEntry s h target x with
      | none => simp [readBatch,e] at ok
      | some next =>
        rw [readBatch,e] at ok
        obtain ⟨same,_,items⟩ := publicSuffix e late
        obtain ⟨none,eq⟩ := ih ok (by simp [items,empty])
        exact ⟨none,eq.trans same⟩

#print axioms appendIff
#print axioms spendIff
#print axioms appendNote
#print axioms conflictsDeferred
#print axioms acceptedLeaf
#print axioms publicSuffix
#print axioms deferredUntilReset
#print axioms selectedReset
#print axioms allCallbacks
#print axioms ignoredAfterFreeze

end Ghost.DataRecovery
