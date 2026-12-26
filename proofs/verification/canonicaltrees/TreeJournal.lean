import TreeWrite

namespace Ghost.CanonicalTrees

structure Roots where
  coin : Nat
  index : Nat
  marker : Nat
  digest : Nat
  deriving DecidableEq

-- Work and digests are observations from previously checked headers.
structure Proof where
  network : Nat × Nat
  linked : Nat
  tip : Nat
  tipHash : Nat
  hashAt : Nat → Option Nat
  headerAt : Nat → Bool
  rootsAt : Nat → Option Roots
  workAt : Nat → Nat
  actual : Forest → Roots

def rootError (expected actual : Roots) : Option Problem :=
  if coinDiff actual.coin expected.coin then some .coinRoot
  else if indexDiff actual.index expected.index then some .indexRoot
  else if markerDiff actual.marker expected.marker then some .markerRoot
  else none

def check (q : Proof) (s : Forest) (b : Block) : Write :=
  if q.hashAt b.height ≠ some b.hash then ⟨s,some .blockHash⟩
  else match q.rootsAt b.height with
    | none => ⟨s,some .roots⟩
    | some h =>
      if b.digest ≠ some h.digest then ⟨s,some .digest⟩ else
      let w := applyBlock s b
      {w with error := w.error <|> rootError h (q.actual w.state)}

theorem rootIff : rootError h actual = none ↔
    actual.coin = h.coin ∧ actual.index = h.index ∧ actual.marker = h.marker := by
  simp [rootError,coinDiff,indexDiff,markerDiff]
  grind

theorem blockIff : (check q s b).error = none ↔
    q.hashAt b.height = some b.hash ∧ ∃ r, q.rootsAt b.height = some r ∧
    b.digest = some r.digest ∧ (applyBlock s b).error = none ∧
    rootError r (q.actual (applyBlock s b).state) = none := by
  by_cases hash : q.hashAt b.height = some b.hash
  · cases r : q.rootsAt b.height with
    | none => simp [check,hash,r]
    | some roots =>
      by_cases hit : b.digest = some roots.digest <;> simp [check,hash,r,hit]
  simp [check,hash]

theorem acceptedState (ok : (check q s b).error = none) :
    (check q s b).state = (applyBlock s b).state ∧ (applyBlock s b).error = none := by
  obtain ⟨hash,r,header,digest,good,_⟩ := blockIff.mp ok
  exact ⟨by simp [check,hash,header,digest],good⟩

theorem checkGrows (q : Proof) (s : Forest) (b : Block) : grows s (check q s b).state := by
  unfold check
  split
  · apply growsSelf
  split
  · apply growsSelf
  split
  · apply growsSelf
  apply partialWrite

-- The stored lengths count both sentinels. The coin frontier is restored
-- by clone. The logical row prefix determines this frontier.
structure Snapshot where
  indexLen : Nat
  markerLen : Nat
  deriving DecidableEq

def save (s : Forest) : Snapshot := ⟨s.coins.length+1,s.spends.length+1⟩
def rewind (s : Forest) (before : Snapshot) : Forest :=
  ⟨s.coins.take (before.indexLen-1),s.spends.take (before.markerLen-1)⟩

theorem rewindPrefix (extension : grows s t) : rewind t (save s) = s := by
  obtain ⟨⟨coins,c⟩,⟨spends,p⟩⟩ := extension
  simp only [rewind,save,Nat.add_sub_cancel,← c,← p,List.take_left]

structure Connected where
  block : Block
  work : Nat
  before : Option Snapshot

def entry (s : Forest) (b : Block) (work : Nat) : Connected :=
  ⟨b,work,if modifies b then some (save s) else none⟩

-- A ghost journal records every application. Only entries above the
-- next checkpoint will be retained by follow.
inductive Journal : Forest → List Connected → Forest → Prop where
  | empty (s) : Journal s [] s
  | step {s t b w tail} (accepted : (applyBlock s b).error = none)
      (rest : Journal (applyBlock s b).state tail t) :
      Journal s (entry s b w :: tail) t

def begin (tip : Forest) (suffix : List Connected) : Forest :=
  match suffix.findSome? Connected.before with
  | some snap => rewind tip snap
  | none => tip

def reconnect (s : Forest) : List Connected → Forest
  | [] => s
  | head::rest => reconnect (applyBlock s head.block).state rest

variable {s t u : Forest} {xs ys : List Connected}

theorem journalGrows (old : Journal s xs t) : grows s t := by
  induction old with
  | empty => apply growsSelf
  | step _ _ ih => exact growsTrans (partialWrite ..) ih

theorem splice (old : Journal s xs t) (fresh : Journal t ys u) :
    Journal s (xs ++ ys) u := by
  induction old with
  | empty => exact fresh
  | step ok _ ih => exact .step ok (ih fresh)

theorem splitJournal (whole : Journal s (xs ++ ys) u) :
    ∃ t, Journal s xs t ∧ Journal t ys u := by
  induction xs generalizing s with
  | nil => exact ⟨s,.empty _,whole⟩
  | cons head tail ih =>
    cases whole with
    | step ok rest =>
      obtain ⟨mid,a,b⟩ := ih rest
      exact ⟨mid,.step ok a,b⟩

theorem cutJournal (whole : Journal s xs u) (k : Nat) :
    ∃ mid, Journal s (xs.take k) mid ∧ Journal mid (xs.drop k) u :=
  splitJournal (by rw [List.take_append_drop]; exact whole)

theorem rewindToAncestor (old : Journal s xs t) : begin t xs = s := by
  induction old with
  | empty => rfl
  | @step base tip b w tail accepted rest ih =>
    cases change : modifies b with
    | true =>
      have grow := growsTrans (partialWrite base b) (journalGrows rest)
      simp [begin,List.findSome?,entry,change,rewindPrefix grow]
    | false =>
      have unchanged := (applySuccess accepted).2.2.trans (idle change)
      simp only [begin,List.findSome?,entry,change,Bool.false_eq_true,if_false]
      exact ih.trans unchanged

theorem replayOld (old : Journal s xs t) : reconnect s xs = t := by
  induction old with
  | empty => rfl
  | step _ _ ih => exact ih

theorem replayAccepts (old : Journal s xs t) :
    ∀ head tail, xs = head::tail → (applyBlock s head.block).error = none := by
  rintro head tail rfl
  cases old with
  | step ok _ => exact ok

structure Run where
  state : Forest
  entries : List Connected
  error : Option (Nat × Problem)

def run (q : Proof) (s : Forest) : List Block → Run
  | [] => ⟨s,[],none⟩
  | b::bs =>
    let w := check q s b
    match w.error with
    | some e => ⟨w.state,[],some (b.height,e)⟩
    | none =>
      let tail := run q w.state bs
      {tail with entries := entry s b (q.workAt b.height) :: tail.entries}

theorem partialRun (q : Proof) (s : Forest) (bs : List Block) : grows s (run q s bs).state := by
  induction bs generalizing s with
  | nil => apply growsSelf
  | cons b bs ih =>
    rw [run]
    dsimp only
    cases e : (check q s b).error
    · exact growsTrans (checkGrows q s b) (ih _)
    · exact checkGrows q s b

theorem runAccepted (ok : (run q s bs).error = none) :
    Journal s (run q s bs).entries (run q s bs).state ∧
      (run q s bs).entries.map Connected.block = bs := by
  induction bs generalizing s with
  | nil => exact ⟨.empty _,rfl⟩
  | cons b bs ih =>
    cases e : (check q s b).error with
    | some fault => simp [run,e] at ok
    | none =>
      simp only [run,e] at ok ⊢
      obtain ⟨j,rows⟩ := ih ok
      obtain ⟨state,valid⟩ := acceptedState e
      refine ⟨.step valid ?_, by simp [entry,rows]⟩
      rw [← state]
      exact j

theorem rollback (old : Journal s xs t) (q : Proof) (bs : List Block) :
    let ancestor := begin t xs
    let trial := run q ancestor bs
    reconnect (rewind trial.state (save ancestor)) xs = t := by
  dsimp only
  rw [rewindToAncestor old,rewindPrefix (partialRun ..),replayOld old]

#print axioms rootIff
#print axioms blockIff
#print axioms acceptedState
#print axioms checkGrows
#print axioms rewindPrefix
#print axioms journalGrows
#print axioms splice
#print axioms splitJournal
#print axioms cutJournal
#print axioms rewindToAncestor
#print axioms replayOld
#print axioms replayAccepts
#print axioms partialRun
#print axioms runAccepted
#print axioms rollback

end Ghost.CanonicalTrees
