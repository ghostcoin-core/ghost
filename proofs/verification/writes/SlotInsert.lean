import SlotBuffers
import PathOrder

namespace Ghost.Writes.IndexSlots

open Ghost.Writes.Paired

-- The lookup indices share the same field layout. A data marker adds
-- a count. A coin marker also carries the appended global position.
inductive Layout where
  | lookup | dataMarker | coinMarker
  deriving DecidableEq

structure Insertion where
  layout : Layout
  low : Nat
  added : Nat
  key : Nat
  oldNext : Nat
  oldIndex : Nat
  extra : Nat
  lowHash : Nat
  addedHash : Nat
  differingBit : Nat
  right : Bool
  subtree : Nat
  -- Reference chosen by lowLeaf, the root or an existing crit-bit child.
  reference : Coordinate

abbrev Entry := Coordinate × Nat

def headers (x : Insertion) : List Entry :=
  [(.leaf x.added valueField, x.key), (.leaf x.added nextField, x.oldNext),
   (.leaf x.added pointerField, x.oldIndex)] ++
  (if x.layout = .coinMarker then [(.leaf x.added extraField, x.extra)] else []) ++
  [(.leaf x.low nextField, x.key), (.leaf x.low pointerField, x.added)] ++
  (if x.layout = .lookup then [] else [(.count, x.added+1)])

def links (x : Insertion) : List Entry :=
  let dir := if x.right then 1 else 0
  [(.branch x.added bitField, x.differingBit),
   (.branch x.added (childField + dir), x.added <<< 1),
   (.branch x.added (childField + (1-dir)), x.subtree),
   (x.reference, (x.added <<< 1) ||| 1)]

def addresses (addr : Address) (entries : List Entry) : List Write :=
  entries.map (fun e => (addr e.1, e.2))

def pathSlots (addr : Address) (db : Store) (x : Insertion) : Slots Nat :=
  let head := (addresses addr (headers x)).foldl place {}
  fun l i => lookup db (some head) (addr (.node l i))

def nodeEdits (rules : Rules Nat) (addr : Address) (db : Store) (x : Insertion) :=
  planned rules (pathSlots addr db x) depth x.low x.added x.lowHash x.addedHash

def nodeEntry (e : Edit Nat) : Entry := (.node e.1.1 e.1.2, e.2)

def edits (rules : Rules Nat) (addr : Address) (db : Store) (x : Insertion) :=
  addresses addr (headers x ++ (nodeEdits rules addr db x).map nodeEntry ++ links x)

theorem fieldLayout : (valueField, nextField, pointerField, extraField, bitField, childField) =
    (0, 1, 2, 3, 0, 1) := by decide

theorem nodePath (rules : Rules Nat) (addr : Address) (db : Store) (x : Insertion)
    (low : x.low < 2^40) (added : x.added < 2^40) :
    let paired := nodeEdits rules addr db x
    let slow := sequential rules (pathSlots addr db x) 40 x.low x.added x.lowHash x.addedHash
    (∀ seen, order seen slow = order seen paired) ∧
      (∀ q v, value q v slow = value q v paired) :=
  pathEquivalence rules _ low added _ _

theorem headCount (x : Insertion) : (headers x).length =
    match x.layout with | .lookup => 5 | .dataMarker => 6 | .coinMarker => 7 := by
  cases h : x.layout <;> simp [headers, h]

theorem linkCount (x : Insertion) : (links x).length = 4 := rfl

theorem nodeCount (rules : Rules Nat) (addr : Address) (db : Store) (x : Insertion)
    (low : x.low < 2^40) (added : x.added < 2^40) :
    (nodeEdits rules addr db x).length = 41 + fork x.low x.added := by
  have h := within low added
  simp only [nodeEdits, planned, separate, commonLevels, segments, depth,
    List.length_append, List.length_map, List.length_range, List.length_range']
  omega

theorem insertCount (rules : Rules Nat) (addr : Address) (db : Store) (x : Insertion)
    (low : x.low < 2^40) (added : x.added < 2^40) :
    (edits rules addr db x).length = (headers x).length + (41 + fork x.low x.added) + 4 := by
  simp [edits, addresses, linkCount, nodeCount rules addr db x low added, Nat.add_assoc]

theorem writeCapacity (rules : Rules Nat) (addr : Address) (db : Store) (x : Insertion)
    (low : x.low < 2^40) (added : x.added < 2^40) :
    (edits rules addr db x).length ≤ reserve := by
  rw [insertCount rules addr db x low added, headCount]
  have h := within low added
  unfold reserve
  split <;> omega

theorem maximum (rules : Rules Nat) (addr : Address) (db : Store) (x : Insertion)
    (low : x.low < 2^40) (added : x.added < 2^40)
    (coin : x.layout = .coinMarker) (last : fork x.low x.added = 40) :
    (edits rules addr db x).length = reserve := by
  rw [insertCount rules addr db x low added, headCount, coin, last]
  rfl

theorem allEdits (rules : Rules Nat) (derive : Derive) (tag : List Nat)
    (db : Store) (x : Insertion) :
    edits rules (optimized derive tag) db x = edits rules (direct derive tag) db x := by
  rw [sameAddress]

def ready (rules : Rules Nat) (derive : Derive) (tag : List Nat) (db : Store) (x : Insertion) :=
  pending ((edits rules (optimized derive tag) db x).foldl stage none)

def reference (rules : Rules Nat) (derive : Derive) (tag : List Nat) (db : Store) (x : Insertion) :=
  (edits rules (direct derive tag) db x).foldl place ({} : Pending)

theorem samePlan (rules : Rules Nat) (derive : Derive) (tag : List Nat)
    (db : Store) (x : Insertion) :
    ready rules derive tag db x = reference rules derive tag db x := by
  rw [ready, reference, allEdits, samePending]
  rfl

-- This comparison operates on the concrete keys, including repeated
-- keys. Both planners must retain the first position and final value.
theorem fullInsert (rules : Rules Nat) (derive : Derive) (tag : List Nat)
    (db : Store) (x : Insertion) (low : x.low < 2^40) (added : x.added < 2^40) :
    let now := ready rules derive tag db x
    let prior := reference rules derive tag db x
    flush now = flush prior ∧ now.order = prior.order ∧ now.words = prior.words ∧
    now.order.Nodup ∧ (flush now).length ≤ reserve ∧
    (∀ k ∈ now.order, ∃ w, now.words k = some w) := by
  rw [samePlan]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact orderOnce {} _ (by simp) (by simp)
  · simp only [flush, List.length_map, reference]
    exact Nat.le_trans (fits {} _) (by simpa using writeCapacity rules (direct derive tag) db x low added)
  · exact noMissing {} _ (by simp)

#print axioms fieldLayout
#print axioms nodePath
#print axioms headCount
#print axioms linkCount
#print axioms nodeCount
#print axioms insertCount
#print axioms writeCapacity
#print axioms maximum
#print axioms allEdits
#print axioms samePlan
#print axioms fullInsert

end Ghost.Writes.IndexSlots
