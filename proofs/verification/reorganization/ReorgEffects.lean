import ReorgIndexes
import HeadRead

namespace Ghost.Reorganization
open HeadPublication

theorem cleared (keys : List Key) (db : Store) (k : Key) :
    keys.foldl remove db k = if k ∈ keys then [] else db k := by
  induction keys generalizing db with
  | nil => simp
  | cons h tail ih =>
    rw [List.foldl_cons, ih]
    by_cases touched : k ∈ tail <;> simp [touched, remove]

theorem replayAppend (i : Block → Index) (db : Store) (as bs : List Block) :
    replay i db (as ++ bs) = replay i (replay i db as) bs := by
  simp only [replay, List.foldl_append]

theorem outside (i : Block → Index) (db : Store) (bs : List Block) (n : Nat)
    (notHere : n ∉ heights bs) : replay i db bs (.canonical n) = db (.canonical n) := by
  induction bs generalizing db with
  | nil => rfl
  | cons b bs ih =>
    simp only [heights,List.map_cons,List.mem_cons,not_or] at notHere
    change replay i (install db (pending b (i b))) bs _ = _
    rw [ih _ notHere.2, afterBatch]
    simp [expected,notHere.1]

theorem fresh (i : Block → Index) (db : Store) (bs : List Block) (t : Nat)
    (notHere : t ∉ txs bs) : replay i db bs (.tx t) = db (.tx t) := by
  induction bs generalizing db with
  | nil => rfl
  | cons b bs ih =>
    simp only [txs,List.flatMap_cons,List.mem_append,not_or] at notHere
    change replay i (install db (pending b (i b))) bs _ = _
    rw [ih _ notHere.2, afterBatch]
    simp [expected,notHere.1]

theorem lastMarker (i : Block → Index) (db : Store) (before after : List Block) (b : Block)
    (last : b.head.number ∉ heights after) :
    replay i db (before ++ b :: after) (.canonical b.head.number) = fixed 32 b.head.hash := by
  rw [replayAppend]
  change replay i (install _ (pending b (i b))) after _ = _
  rw [outside _ _ _ _ last, afterBatch]
  simp [expected]

theorem lastTransaction (i : Block → Index) (db : Store) (before after : List Block)
    (b : Block) (t : Nat) (inside : t ∈ b.transactions) (last : t ∉ txs after) :
    replay i db (before ++ b :: after) (.tx t) = minimal b.head.number := by
  rw [replayAppend]
  change replay i (install _ (pending b (i b))) after _ = _
  rw [fresh _ _ _ _ last, afterBatch]
  simp [expected,inside]

theorem cleanedTx (i : Block → Index) (s : Store) (p : Plan) (reads : List Nat) (t : Nat) :
    cleaned i s p reads (.tx t) =
      if t ∈ deletion p then [] else replay i s (intermediate p) (.tx t) := by
  simp [cleaned, cleared, cleanKeys]

theorem cleanedMarker (i : Block → Index) (s : Store) (p : Plan) (reads : List Nat) (n : Nat) :
    cleaned i s p reads (.canonical n) =
      if n ∈ obsolete p reads then [] else replay i s (intermediate p) (.canonical n) := by
  simp [cleaned, cleared, cleanKeys]

theorem finalMarker (i : Block → Index) (s : Store) (p : Plan) (reads : List Nat)
    (tip : Block) (n : Nat) :
    publish i s p reads tip (.canonical n) =
      if n = tip.head.number then fixed 32 tip.head.hash else
      if n ∈ obsolete p reads then [] else replay i s (intermediate p) (.canonical n) := by
  rw [publish, afterBatch]
  simp [expected, cleanedMarker]

theorem finalTx (i : Block → Index) (s : Store) (p : Plan) (reads : List Nat)
    (tip : Block) (t : Nat) :
    publish i s p reads tip (.tx t) =
      if t ∈ tip.transactions then minimal tip.head.number else
      if t ∈ deletion p then [] else replay i s (intermediate p) (.tx t) := by
  rw [publish, afterBatch]
  simp [expected, cleanedTx]

theorem staysGone (i : Block → Index) (s : Store) (p : Plan) (reads : List Nat)
    (tip : Block) (t : Nat) (gone : t ∈ deletion p) (absent : t ∉ tip.transactions)
    (d : Content) (ancient : Nat → Option Bytes) (legacy : Bytes → Option Nat) :
    readTransaction (publish i s p reads tip) d ancient legacy t = none := by
  simp [readTransaction, txHeight, finalTx, absent, gone]

theorem resurrected (i : Block → Index) (s : Store) (p : Plan) (reads : List Nat)
    (tip : Block) (t : Nat) (removed : t ∈ deletion p) (returns : t ∈ tip.transactions) :
    cleaned i s p reads (.tx t) = [] ∧
    publish i s p reads tip (.tx t) = minimal tip.head.number := by
  simp [cleanedTx, finalTx, removed, returns]

theorem neverTouched (i : Block → Index) (s : Store) (p : Plan) (reads : List Nat)
    (tip : Block) (t : Nat) (old : t ∉ txs p.dropped)
    (other : t ∉ txs (intermediate p)) (absent : t ∉ tip.transactions) :
    publish i s p reads tip (.tx t) = s (.tx t) := by
  simp [finalTx, absent, deletion, differenceIff, old, fresh i s _ _ other]

theorem tipRead (i : Block → Index) (s : Store) (p : Plan) (reads : List Nat)
    (tip : Block) (valid : Valid tip) (d : Content) (ancient : Nat → Option Bytes)
    (legacy : Bytes → Option Nat) (t : Nat) (member : t ∈ tip.transactions)
    (height : tip.head.number ≠ 0) (nonzero : tip.head.hash ≠ 0)
    (live : ancient tip.head.number = some []) (body : Nat)
    (loaded : d.body tip.head.hash tip.head.number = some body)
    (contents : d.transactions body = tip.transactions) :
    readTransaction (publish i s p reads tip) d ancient legacy t =
      some ⟨tip.head.hash, tip.head.number, tip.transactions.idxOf t⟩ :=
  readWritten (cleaned i s p reads) _ tip (i tip) (fun _ _ => rfl) valid
    d ancient legacy t member height nonzero live body loaded contents

end Ghost.Reorganization

#print axioms Ghost.Reorganization.cleared
#print axioms Ghost.Reorganization.replayAppend
#print axioms Ghost.Reorganization.outside
#print axioms Ghost.Reorganization.fresh
#print axioms Ghost.Reorganization.lastMarker
#print axioms Ghost.Reorganization.lastTransaction
#print axioms Ghost.Reorganization.cleanedTx
#print axioms Ghost.Reorganization.cleanedMarker
#print axioms Ghost.Reorganization.finalMarker
#print axioms Ghost.Reorganization.finalTx
#print axioms Ghost.Reorganization.staysGone
#print axioms Ghost.Reorganization.resurrected
#print axioms Ghost.Reorganization.neverTouched
#print axioms Ghost.Reorganization.tipRead
