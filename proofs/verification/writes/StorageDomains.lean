import WriteHistory
import OpeningLayout

namespace Ghost.Writes
open Spend

inductive Purpose where
  | links | boundary
  deriving DecidableEq, Repr

def domain : Family → List Nat
  | .coin => Opening.coin.markerTag
  | .data => Opening.data.markerTag

def otherDomain : Family → Purpose → List Nat
  | .coin,.links => nodeTagCoinMarkerSetSlot
  | .data,.links => nodeTagMarkerSetSlot
  | _,.boundary => nodeTagBlockLookupSlot

theorem domains (a b : Family) (k : Purpose) (left right : List Nat) :
    domain a ++ left ≠ otherDomain b k ++ right := by
  intro eq
  have start := congrArg List.head? eq
  cases a <;> cases b <;> cases k <;>
    simp [domain,otherDomain,Opening.coin,Opening.data,nodeTagCoinMarkerSetSlot,
      nodeTagMarkerSetSlot,nodeTagBlockLookupSlot] at start

abbrev Hash := List Nat → Word
def rawSlot (H : Hash) (a : Family) (body : List Nat) : Slot :=
  (marker a,H (domain a ++ body))

def update (H : Hash) (b : Family) (k : Purpose) (bytes : List Nat) (value : Word) :=
  Write.index b (H (otherDomain b k ++ bytes)) value

/-- Binding only for the marker input and this metadata input. -/
def Binds (H : Hash) (x y : List Nat) := H x = H y → x = y

theorem harmless {H a b body k bytes}
    (agree : Binds H (domain a ++ body) (otherDomain b k ++ bytes)) (value) :
    separate (rawSlot H a body) (update H b k bytes value) := by
  intro _ eq
  exact domains a b k body bytes (agree eq)

theorem metadataQuiet {H a b body k bytes}
    (agree : Binds H (domain a ++ body) (otherDomain b k ++ bytes)) (value s) :
    Write.apply s (update H b k bytes value) (rawSlot H a body) =
      s (rawSlot H a body) :=
  oneWrite (familyReserved a) (harmless agree value) s

-- Cover arbitrary order, values and repetitions. The marker itself is
-- written only via the guard in Trace.raw.
inductive Auxiliary (H : Hash) (a : Family) (body : List Nat) : Write → Prop where
  | ledger (account key value) : Auxiliary H a body (.fixed account key value)
  | vm {w} (ok : Executed w) : Auxiliary H a body w
  | metadata {b k bytes} (agree : Binds H (domain a ++ body) (otherDomain b k ++ bytes))
      (value) : Auxiliary H a body (update H b k bytes value)

theorem separatedEdits {H a body edits}
    (ok : ∀ w ∈ edits, Auxiliary H a body w) (s) :
    Trace (rawSlot H a body) s [] (List.foldl Write.apply s edits) := by
  apply Trace.edit
  intro w mem
  cases ok w mem with
  | ledger => trivial
  | vm valid =>
    obtain ⟨_,_,_,ctx,h⟩ := valid
    exact frameWrite ctx h _
  | metadata agree value => exact harmless agree value

theorem guardedAndStored {H a body edits s wrote} (x : Spend)
    (guard : markSpent s x.slot = some wrote)
    (ok : ∀ w ∈ edits, Auxiliary H a body w) :
    let p := rawSlot H a body
    let t := List.foldl Write.apply wrote edits
    used s p + ([x].map Spend.slot).count p = used t p ∧
      (p = x.slot → t p = 1) := by
  have h := Trace.join (.raw x guard) (separatedEdits ok wrote)
  exact ⟨exactCount (familyReserved a) h,fun eq =>
    occupiedWord (familyReserved a) h (by simp [eq])⟩

end Ghost.Writes

#print axioms Ghost.Writes.domains
#print axioms Ghost.Writes.harmless
#print axioms Ghost.Writes.metadataQuiet
#print axioms Ghost.Writes.separatedEdits
#print axioms Ghost.Writes.guardedAndStored
