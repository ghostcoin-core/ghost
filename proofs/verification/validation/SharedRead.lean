import Validation

namespace Ghost.Validation

-- Labels stand for entire decoded frontiers, lists, roots or errors.
-- Both reads see the same post-block state at the same height. A
-- callback is a function of the data actually passed to it.
structure LocalState where
  release : Except Nat Unit
  coin : Except Nat Nat
  data : Except Nat Nat
  coinRoot : Nat → Nat
  dataRoot : Nat → Nat
  dataMarker : Except Nat Nat
  coinLookup : Except Nat Nat
  dataLookup : Except Nat Nat
  coinMarker : Except Nat Nat
  coinLeaves : Nat → Except Nat Nat
  dataLeaves : Nat → Except Nat Nat
  spentCoin : Except Nat Nat
  spentData : Except Nat Nat
  digest : Nat → Nat → Nat → Nat → Nat

def obtainTree (provided : Option Nat) (load : Except Nat Nat) : Except Nat Nat :=
  match provided with
  | none => load
  | some x => .ok x

def blockDigest (s : LocalState) (a b : Option Nat) : Except Nat Nat := do
  let coin ← obtainTree a s.coin
  let ci ← s.coinLeaves coin
  let data ← obtainTree b s.data
  let di ← s.dataLeaves data
  let cm ← s.spentCoin
  let dm ← s.spentData
  return s.digest ci di cm dm

def readRest (s : LocalState) (x y : Nat) (a b : Option Nat) :
    Except Nat (Field → Nat) := do
  let dm ← s.dataMarker
  let ci ← s.coinLookup
  let di ← s.dataLookup
  let cm ← s.coinMarker
  let lookupRoot ← blockDigest s a b
  return fun
    | .coinTreeRoot => s.coinRoot x
    | .dataTreeRoot => s.dataRoot y
    | .dataMarkerRoot => dm
    | .coinLookupRoot => ci
    | .dataLookupRoot => di
    | .coinMarkerRoot => cm
    | .lookupDigest => lookupRoot

-- An independent read validates release parameters at each tree
-- entry. Requiring the same successful check again is redundant.
def separateReads (s : LocalState) : Except Nat (Field → Nat) := do
  let _ ← s.release
  let x ← s.coin
  let _ ← s.release
  let y ← s.data
  readRest s x y none none

def sharedReads (s : LocalState) : Except Nat (Field → Nat) := do
  let _ ← s.release
  let x ← s.coin
  let y ← s.data
  readRest s x y (some x) (some y)

theorem shareDigest (s : LocalState) {x y : Nat}
    (coin : s.coin = .ok x) (data : s.data = .ok y) :
    blockDigest s (some x) (some y) = blockDigest s none none := by
  simp [blockDigest, obtainTree, coin, data]

theorem shareTail (s : LocalState) {x y : Nat}
    (coin : s.coin = .ok x) (data : s.data = .ok y) :
    readRest s x y (some x) (some y) = readRest s x y none none := by
  simp only [readRest, shareDigest s coin data]

theorem shareAll (s : LocalState) : sharedReads s = separateReads s := by
  cases rel : s.release with
  | error e => simp [sharedReads, separateReads, rel, bind, Except.bind]
  | ok u =>
    cases coin : s.coin with
    | error e => simp [sharedReads, separateReads, rel, coin, bind, Except.bind]
    | ok x =>
      cases data : s.data with
      | error e => simp [sharedReads, separateReads, rel, coin, data, bind, Except.bind]
      | ok y =>
        simp [sharedReads, separateReads, rel, coin, data, bind, Except.bind, shareTail s coin data]

def asRoots (given : Field → Option Nat) : Except Nat (Field → Nat) → Roots
  | .error _ => ⟨given, fun _ => 0, true⟩
  | .ok f => ⟨given, f, false⟩

theorem sameStateCheck (s : LocalState) (post : Post) (given : Field → Option Nat) :
    validateState { post with roots := asRoots given (sharedReads s) } =
    validateState { post with roots := asRoots given (separateReads s) } := by
  rw [shareAll]

theorem failedRead {s : LocalState} {e : Nat} (failed : sharedReads s = .error e)
    (given : Field → Option Nat) :
    treeValid (asRoots given (sharedReads s)) ↔ ∀ f, given f = none := by
  simp [failed, treeValid, absent, asRoots]

theorem publishedValues {s : LocalState} {actual : Field → Nat}
    (success : sharedReads s = .ok actual) (given : Field → Option Nat) :
    complete (asRoots given (separateReads s)) ↔ ∀ f, given f = some (actual f) := by
  rw [← shareAll, success]
  rfl

-- Count logical frontier loads for a successful read. Set lookups and
-- digest construction use the same arguments and are not counted.
def loads (a b : Option Nat) : Nat :=
  (if a.isSome then 0 else 1) + (if b.isSome then 0 else 1)

theorem savedLoads (x y : Nat) : 2 + loads (some x) (some y) + 2 =
    2 + loads none none := rfl

end Ghost.Validation

#print axioms Ghost.Validation.shareDigest
#print axioms Ghost.Validation.shareTail
#print axioms Ghost.Validation.shareAll
#print axioms Ghost.Validation.sameStateCheck
#print axioms Ghost.Validation.failedRead
#print axioms Ghost.Validation.publishedValues
#print axioms Ghost.Validation.savedLoads
