import ReorgCanonical

namespace Ghost.Reorganization
open HeadPublication

-- Query the transaction index once after branch replacement. Assume
-- no concurrent refill or eviction of this entry between these calls.
def fetch (prior : Option Location) (r : Search) (raw : Option Location)
    (progress : Option Bool) :=
  (lookup (remaining prior r) raw progress, cacheFill (remaining prior r) raw)

theorem unchangedOnStop (prior : Option Location) (raw : Option Location)
    (e : Failure) (progress : Option Bool) :
    fetch prior (.stop e) raw progress = (lookup prior raw progress, cacheFill prior raw) := rfl

theorem retainedOnStop (v : Location) (raw : Option Location) (e : Failure)
    (progress : Option Bool) :
    fetch (some v) (.stop e) raw progress = (.found v, none) := rfl

theorem purge (x y : Option Location) (p : Plan) (raw : Option Location)
    (progress : Option Bool) :
    fetch x (.ok p) raw progress = fetch y (.ok p) raw progress := rfl

theorem firstLookup (prior : Option Location) (p : Plan) (raw : Option Location)
    (progress : Option Bool) (v : Location) :
    (fetch prior (.ok p) raw progress).1 = .found v ↔ raw = some v := by
  cases raw <;> by_cases h : progress = some false <;> simp [fetch, remaining, lookup, h]

theorem readTwice (prior : Option Location) (p : Plan) (v : Location)
    (progress : Option Bool) (other : Option Location) (later : Option Bool) :
    fetch prior (.ok p) (some v) progress = (.found v, some v) ∧
    lookup (fetch prior (.ok p) (some v) progress).2 other later = .found v :=
  ⟨rfl,rfl⟩

theorem discarded (prior : Option Location) (i : Block → Index) (db : Store)
    (p : Plan) (reads : List Nat) (tip : Block) (t : Nat) (gone : t ∈ deletion p)
    (absent : t ∉ tip.transactions) (d : Content) (cold : Nat → Option Bytes)
    (legacy : Bytes → Option Nat) (progress : Option Bool) :
    fetch prior (.ok p) (readTransaction (publish i db p reads tip) d cold legacy t) progress =
      (if progress = some false then Lookup.indexing else .missing, none) := by
  rw [staysGone i db p reads tip t gone absent d cold legacy]
  rfl

theorem atTip (prior : Option Location) (i : Block → Index) (db : Store)
    (p : Plan) (reads : List Nat) (tip : Block) (valid : Valid tip)
    (d : Content) (cold : Nat → Option Bytes) (legacy : Bytes → Option Nat)
    (t : Nat) (inside : t ∈ tip.transactions) (height : tip.head.number ≠ 0)
    (nonzero : tip.head.hash ≠ 0) (live : cold tip.head.number = some []) (body : Nat)
    (loaded : d.body tip.head.hash tip.head.number = some body)
    (contents : d.transactions body = tip.transactions) (progress : Option Bool) :
    let loc : Location := ⟨tip.head.hash, tip.head.number, tip.transactions.idxOf t⟩
    fetch prior (.ok p) (readTransaction (publish i db p reads tip) d cold legacy t) progress =
      (.found loc, some loc) := by
  rw [tipRead i db p reads tip valid d cold legacy t inside height nonzero live body loaded contents]
  rfl

theorem earlierWrite (prior : Option Location) (i : Block → Index) (db : Store)
    (p : Plan) (tip : Block) (k : Nat) (d : Content) (cold : Nat → Option Bytes)
    (legacy : Bytes → Option Nat) (run : Run db cold p k)
    (span : Span p tip (probes db cold p k))
    (b : Block) (before after : List Block) (order : intermediate p = before ++ b :: after)
    (t : Nat) (inside : t ∈ b.transactions) (last : t ∉ txs after)
    (absent : t ∉ tip.transactions) (valid : Valid b) (present : b.head.hash ≠ 0)
    (live : cold b.head.number = some []) (body : Nat)
    (loaded : d.body b.head.hash b.head.number = some body)
    (contents : d.transactions body = b.transactions) (progress : Option Bool) :
    let loc : Location := ⟨b.head.hash, b.head.number, b.transactions.idxOf t⟩
    fetch prior (.ok p) (readTransaction (afterHead i db cold p k tip) d cold legacy t) progress =
      (.found loc, some loc) := by
  rw [afterHead, readUntil i db cold p tip k run span,
      beforeRead i db p tip _ [] span b before after order t inside last absent valid present
        d cold legacy live body loaded contents]
  rfl

end Ghost.Reorganization

#print axioms Ghost.Reorganization.unchangedOnStop
#print axioms Ghost.Reorganization.retainedOnStop
#print axioms Ghost.Reorganization.purge
#print axioms Ghost.Reorganization.firstLookup
#print axioms Ghost.Reorganization.readTwice
#print axioms Ghost.Reorganization.discarded
#print axioms Ghost.Reorganization.atTip
#print axioms Ghost.Reorganization.earlierWrite
