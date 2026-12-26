import MixedOpening
import PrivateEntries

namespace Ghost.DataFlow

open Ghost.Opening (Holder)
open Ghost.NoteStock (Change changes)
open Ghost.PrivateSettlement (positions count)

def coins (rs : List Block) : List Change := rs.flatMap (fun r => r.items.map Item.coinMove)

def dataMarker : Item → List Nat
  | .close c => [c.marker]
  | _ => []

def stores : Item → Nat
  | .store .. => 1
  | _ => 0

def labels (rs : List Block) : List Nat := rs.flatMap (fun r => r.items.flatMap dataMarker)
def leaves (rs : List Block) : Nat := (rs.map fun r => (r.items.map stores).sum).sum

variable {xs : List Holder} {p q u : Ledger} {room : Nat} {a : Item} {r : Block}
  {as : List Item} {rs : List Block} {parent : Quote.Parent}

theorem fileOrder (yes : one xs p q r room a = some u) :
    u.files.markers.reverse = q.files.markers.reverse ++ dataMarker a ∧
    u.files.issued.length = q.files.issued.length + stores a := by
  have msg := (taken yes).2.2.1
  cases a with
  | coin j =>
    have same : q.files = u.files := Option.some.inj msg
    simp [same,dataMarker,stores]
  | store who nonce label offer usage =>
    rw [Item.fileMove,update] at msg
    split at msg
    · rw [← Option.some.inj msg]
      simp [NoteStock.deposit,dataMarker,stores]
    · contradiction
  | close c =>
    obtain ⟨_,_,_,_,eq⟩ := removed msg
    simp [eq,remove,dataMarker,stores]

theorem itemOrder (yes : many xs p r q room as = some u) :
    NoteStock.changes q.coin.book (as.map Item.coinMove) = some u.coin.book ∧
    u.files.markers.reverse = q.files.markers.reverse ++ as.flatMap dataMarker ∧
    u.files.issued.length = q.files.issued.length + (as.map stores).sum := by
  induction as generalizing q room with
  | nil => cases yes; simp [NoteStock.changes]
  | cons a as ih =>
    rw [many] at yes
    cases h : one xs p q r room a with
    | none => simp [h] at yes
    | some v =>
      rw [h,Option.bind_some] at yes
      obtain ⟨path,marks,len⟩ := ih yes
      obtain ⟨added,cnt⟩ := fileOrder h
      refine ⟨?_,?_,?_⟩
      · rw [List.map_cons,NoteStock.changes,(taken h).2.1,Option.bind_some]
        exact path
      · rw [marks,added,List.append_assoc,List.flatMap_cons]
      · rw [len,cnt,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem blockOrder (yes : run xs q rs = some u) :
    NoteStock.changes q.coin.book (coins rs) = some u.coin.book ∧
    u.files.markers.reverse = q.files.markers.reverse ++ labels rs ∧
    u.files.issued.length = q.files.issued.length + leaves rs := by
  induction rs generalizing q with
  | nil => cases yes; simp [coins,NoteStock.changes,labels,leaves]
  | cons r rs ih =>
    rw [run] at yes
    cases h : step xs q r with
    | none => simp [h] at yes
    | some v =>
      rw [h,Option.bind_some] at yes
      obtain ⟨_,w,visit,rfl⟩ := formed h
      obtain ⟨first,added,cnt⟩ := itemOrder visit
      obtain ⟨path,marks,len⟩ := ih yes
      refine ⟨?_,?_,?_⟩
      · rw [coins,List.flatMap_cons,NoteStock.compose,first,Option.bind_some]
        exact path
      · change u.files.markers.reverse = w.files.markers.reverse ++ labels rs at marks
        rw [marks,added,List.append_assoc]
        rfl
      · change u.files.issued.length = w.files.issued.length + leaves rs at len
        rw [len,cnt,Nat.add_assoc]
        rfl

theorem storedOrder (yes : run xs (initial parent) rs = some u) :
    (positions 0 (coins rs)).map Prod.fst = u.coin.book.markers.reverse ∧
    u.files.markers.reverse = labels rs ∧
    u.coin.book.issued.length = count (coins rs) ∧ u.files.issued.length = leaves rs := by
  obtain ⟨path,marks,len⟩ := blockOrder yes
  refine ⟨(PrivateSettlement.ordered 0 path).symm,marks,?_,?_⟩
  · simpa [NoteStock.empty] using PrivateSettlement.appended NoteStock.origin path
  · simpa [initial,NoteStock.empty] using len

theorem orderedOnce (fit : parent.base < 2^128) (yes : run xs (initial parent) rs = some u) :
    ((positions 0 (coins rs)).map Prod.fst).Nodup ∧ (labels rs).Nodup ∧
    ∀ entry ∈ positions 0 (coins rs), entry.2 < u.coin.book.issued.length := by
  obtain ⟨order,marks,number,_⟩ := storedOrder yes
  have valid := (recorded fit yes).valid
  rw [order,← marks,number]
  refine ⟨(List.reverse_perm _).nodup_iff.mpr valid.coins.unique,
    (List.reverse_perm _).nodup_iff.mpr valid.files.unique,?_⟩
  rintro ⟨_,_⟩ h
  simpa using (PrivateSettlement.inRange 0 h).2

#print axioms fileOrder
#print axioms itemOrder
#print axioms blockOrder
#print axioms storedOrder
#print axioms orderedOnce

end Ghost.DataFlow
