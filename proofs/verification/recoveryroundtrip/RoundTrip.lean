import RoundLayout
import RoundCache

namespace Ghost.RecoveryRoundtrip

open PathRecovery

structure Store where
  bg : Image
  op : Operations
  order : Order
  height : Nat
  ids : StateIDs
  parentID : Nat
  tail : Nat

def record (s : Store) (b : Base) (p : Point) : History :=
  ⟨⟨s.op.world (parent s.bg b),s.op.world (post s.bg b p),s.height,[]⟩,[row b p]⟩

-- External trie behavior, fixed header widths and chain retention.
-- The available history bytes are constructed below, never assumed.
structure Backing (s : Store) (b : Base) (p : Point) : Prop where
  parentValid : valid s.op (parent s.bg b)
  parentRoot : bound 32 (s.op.world (parent s.bg b))
  postRoot : bound 32 (s.op.world (post s.bg b p))
  height : bound 8 s.height
  separateRoots : s.op.world (post s.bg b p) ≠ s.op.world (parent s.bg b)
  perms : Permutes s.order
  lookup : s.ids (s.op.world (parent s.bg b)) = some s.parentID
  kept : s.tail ≤ s.parentID

def recover (s : Store) (b : Base) (p : Point) :=
  retained s.op s.order (s.op.world (parent s.bg b))
    (layer s.op (post s.bg b p) (s.parentID + 1)) s.ids s.tail [writeHistory (record s b p)]

def readSlot (state : Image) (owner k : Nat) : Option Blob :=
  let data := contents (state owner) k
  StateFinal.decodeWord (if data = [] then none else some data)

def afterRead (s : Store) (b : Base) (p : Point) (k : Nat) : Option Blob :=
  (recover s b p).bind (fun out => readSlot out.1.state b.owner k)

variable {b : Base} {p : Point} {s : Store} {xs : StateFinal.Writes}

theorem linked (words : Words b) (run : Run b p xs) (fits : Fits b xs)
    (db : Backing s b p) :
    Link s.op (parent s.bg b) (post s.bg b p) (record s b p) := by
  have head : (record s b p).header.fits :=
    ⟨db.parentRoot,db.postRoot,db.height,by simp [record]⟩
  exact ⟨admissible words (reached words run) fits _ head,db.parentValid,
    originals s.bg words run,rfl,rfl,rfl⟩

theorem storedHistory (words : Words b) (run : Run b p xs) (fits : Fits b xs)
    (db : Backing s b p) :
    readHistory (writeHistory (record s b p)) = some (record s b p) :=
  historyBack (linked words run fits db).format

theorem retainedBlock (words : Words b) (run : Run b p xs) (fits : Fits b xs)
    (db : Backing s b p) :
    recover s b p = some (layer s.op (parent s.bg b) s.parentID,
      remaining s.ids [record s b p]) ∧
    remaining s.ids [record s b p] (s.op.world (parent s.bg b)) = some s.parentID ∧
    remaining s.ids [record s b p] (s.op.world (post s.bg b p)) = none := by
  have chain : Chain s.op (parent s.bg b) (post s.bg b p) [record s b p] :=
    .push .start (linked words run fits db) db.separateRoots
  obtain ⟨ok,target,removed⟩ := closedRecovery chain db.perms (by simp) s.ids db.lookup db.kept
  exact ⟨ok,target,removed _ List.mem_cons_self⟩

theorem rewrap (b : Base) (v : Nat) :
    let encoded := blob (stored b v)
    (if encoded = [] then none else some encoded) = stored b v := by
  simp only [blob,stored,StateFinal.encodeWord]
  split
  · rfl
  · simp only [Option.getD_some,StateFinal.encodeShort]
    split
    next low =>
      obtain ⟨byte,eq,_⟩ := StateFinal.lowSingle _ low
      simp [eq]
    · rfl

theorem readRendered (words : Words b) (bg : Image) (slim : Blob)
    (values : Nat → Nat) (k : Nat) :
    readSlot (render bg b slim values) b.owner k = some (b.word (values k)) := by
  simp only [readSlot,render,put,↓reduceIte,contents,rewrap]
  exact StateFinal.wordRoundtrip _ (words.width _)

theorem beforeRead (words : Words b) (run : Run b p xs) (bg : Image) (k : Nat) :
    readSlot (post bg b p) b.owner k = some (b.word (StateFinal.patch b.disk xs k)) := by
  rw [postValues bg (reached words run)]
  exact readRendered words _ _ _ _

theorem recoveredRead (words : Words b) (run : Run b p xs) (fits : Fits b xs)
    (db : Backing s b p) (k : Nat) : afterRead s b p k = some (b.word (b.disk k)) := by
  rw [afterRead,(retainedBlock words run fits db).1]
  exact readRendered words _ _ _ _

-- Both views of the committed object, the encoded staged maps, and the
-- parent reached through the retained freezer record agree for every key.
theorem roundTrip (words : Words b) (run : Run b p xs) (fits : Fits b xs)
    (db : Backing s b p) (source : StateFinal.Backend) (k : Nat) :
    let want := StateFinal.patch b.disk xs k
    StateFinal.get source (StateFinal.nodeCommit p.obj) k = want ∧
    StateFinal.getCommitted source (StateFinal.nodeCommit p.obj) k = want ∧
    readSlot (post s.bg b p) b.owner k = some (b.word want) ∧
    afterRead s b p k = some (b.word (b.disk k)) := by
  have committed := readCommitted words run source k
  exact ⟨committed.1,committed.2,beforeRead words run _ k,recoveredRead words run fits db k⟩

def pair (b : Base) (x y : Batch) := phase b (deepCopy b (phase b (start b) x) x.writes) y

theorem copiedPair (b : Base) (x y : Batch) (words : Words b) :
    Run b (pair b x y) (x.writes ++ y.writes) :=
  .next (deepRun words (.first x)) y

end Ghost.RecoveryRoundtrip

#print axioms Ghost.RecoveryRoundtrip.linked
#print axioms Ghost.RecoveryRoundtrip.storedHistory
#print axioms Ghost.RecoveryRoundtrip.retainedBlock
#print axioms Ghost.RecoveryRoundtrip.rewrap
#print axioms Ghost.RecoveryRoundtrip.readRendered
#print axioms Ghost.RecoveryRoundtrip.beforeRead
#print axioms Ghost.RecoveryRoundtrip.recoveredRead
#print axioms Ghost.RecoveryRoundtrip.roundTrip
#print axioms Ghost.RecoveryRoundtrip.copiedPair
