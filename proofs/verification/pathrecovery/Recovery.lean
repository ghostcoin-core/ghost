import HistoryCodec
import DeltaRestore
import RecoveryRules

namespace Ghost.PathRecovery

variable {parent mid post : Image} {op : Operations} {order : Order}
variable {h : History} {hs : List History}

-- The producer supplies the exact original account and slot values. This
-- obligation is stated on values, independent of the archive or replay code.
structure Link (op : Operations) (parent post : Image) (h : History) : Prop where
  format : Admissible h
  validParent : valid op parent
  delta : Delta parent post h.entries
  fromRoot : h.header.parent = op.world parent
  toRoot : h.header.root = op.world post
  complete : h.header.incomplete = []

-- The target's ID is the retained occurrence of its root. Other roots
-- may recur. Histories are stored from oldest to newest.
inductive Chain (op : Operations) (parent : Image) : Image → List History → Prop
  | start : Chain op parent parent []
  | push {mid post : Image} {h : History} {hs : List History}
      (older : Chain op parent mid hs) (link : Link op mid post h)
      (distinct : op.world post ≠ op.world parent) : Chain op parent post (hs ++ [h])

def Permutes (order : Order) := ∀ entries, Iteration entries (order entries)

def layer (op : Operations) (state : Image) (id : Nat) : Disk := ⟨id,op.world state,state⟩

theorem singleParent (link : Link op parent post h) (perm : Permutes order) (id : Nat) :
    readDelta op order (layer op post (id+1)) (writeHistory h) = .ok (layer op parent id) := by
  simp only [readDelta,historyBack link.format,nodeRevert,link.toRoot,link.complete,link.fromRoot,
    layer,applyDelta link.validParent link.delta link.format.order (perm h.entries)]
  simp

theorem scanAppend (target : Root) (xs ys : List Archive) :
    scan target (xs ++ ys) = (scan target xs).bind (fun root => scan root ys) := by
  induction xs generalizing target with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append,scan]
    cases getMeta a.header <;> simp only [Option.bind_none]
    split <;> simp [ih]

theorem scanAll (chain : Chain op parent post hs) :
    scan (op.world parent) (hs.map writeHistory) = some (op.world post) := by
  induction chain with
  | start => rfl
  | push older l distinct ih =>
    rw [List.map_append,scanAppend,ih]
    simp [scan,writeHistory,archive,metadataBack l.format.header,l.fromRoot,l.toRoot,l.complete]

theorem reachable (chain : Chain op parent post hs) (start : Nat) (different : hs ≠ []) :
    recoverable (op.world parent) (some start) (start + hs.length) (hs.map writeHistory) = true := by
  have lt : start < start + hs.length := by
    have pos := List.length_pos_iff.mpr different
    omega
  simp [recoverable,lt,scanAll chain]

theorem reversed (chain : Chain op parent post hs) (perm : Permutes order) (start : Nat) :
    walk op order (op.world parent) (layer op post (start+hs.length))
      (hs.map writeHistory).reverse = .ok (layer op parent start) := by
  induction chain with
  | start => simp [walk,layer]
  | @push mid post h hs older link distinct ih =>
    have count : start + (hs ++ [h]).length = start + hs.length + 1 := by simp [Nat.add_assoc]
    have more : (layer op post (start + hs.length + 1)).root ≠ op.world parent := distinct
    rw [count,List.map_append,List.reverse_append]
    simp only [List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,walk,if_neg more,singleParent link perm,ih]

theorem recoverParent (chain : Chain op parent post hs) (perm : Permutes order) (start : Nat)
    (different : hs ≠ []) :
    nodeRecover op order (op.world parent) (some start) (layer op post (start+hs.length))
      (hs.map writeHistory) = .ok (layer op parent start) := by
  have can : recoverable (op.world parent) (some start) (layer op post (start+hs.length)).id
      (hs.map writeHistory) = true := reachable chain start different
  simp only [nodeRecover,can,↓reduceIte,reversed chain perm]

theorem sameParent (chain : Chain op parent post hs) (p : Permutes order) {other : Order}
    (q : Permutes other) (start : Nat) (different : hs ≠ []) :
    nodeRecover op order (op.world parent) (some start) (layer op post (start+hs.length))
      (hs.map writeHistory) =
    nodeRecover op other (op.world parent) (some start) (layer op post (start+hs.length))
      (hs.map writeHistory) := by
  rw [recoverParent chain p start different,recoverParent chain q start different]

end Ghost.PathRecovery

#print axioms Ghost.PathRecovery.singleParent
#print axioms Ghost.PathRecovery.scanAppend
#print axioms Ghost.PathRecovery.scanAll
#print axioms Ghost.PathRecovery.reachable
#print axioms Ghost.PathRecovery.reversed
#print axioms Ghost.PathRecovery.recoverParent
#print axioms Ghost.PathRecovery.sameParent
