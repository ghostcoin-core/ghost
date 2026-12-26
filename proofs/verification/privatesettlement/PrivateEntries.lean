import PrivateBranch

namespace Ghost.PrivateSettlement

open Ghost.NoteStock (Book Sound Change changes)

def count (ds : List Change) := (ds.map Change.appends).sum

def markerAt (n : Nat) : Change → List (Nat × Nat)
  | .spend _ k _ _ _ => [(k,n)]
  | _ => []

def positions : Nat → List Change → List (Nat × Nat)
  | _, [] => []
  | n, d :: ds => markerAt n d ++ positions (n + d.appends) ds

variable {b c : Book} {ds es : List Change}

theorem countAdd (ds es : List Change) :
    count (ds ++ es) = count ds + count es := by simp [count]

theorem concatenate (n : Nat) (ds es : List Change) :
    positions n (ds ++ es) = positions n ds ++ positions (n + count ds) es := by
  induction ds generalizing n with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.cons_append,positions,ih,List.append_assoc,count,List.map_cons,
      List.sum_cons,Nat.add_assoc]

theorem appended (ok : Sound b) (run : changes b ds = some c) :
    c.issued.length = b.issued.length + count ds := by
  induction ds generalizing b with
  | nil => cases run; rfl
  | cons d ds ih =>
    rw [changes] at run
    cases h : NoteStock.edit b d with
    | none => simp [h] at run
    | some a =>
      rw [h] at run
      have one := NoteStock.step ok h
      rw [ih one.valid run,one.appendCount,Nat.add_assoc]
      rfl

theorem markOne {d : Change} (n : Nat) (run : NoteStock.edit b d = some c) :
    c.markers.reverse = b.markers.reverse ++ (markerAt n d).map Prod.fst := by
  cases d with
  | idle => cases run; simp [markerAt]
  | add note =>
    rw [NoteStock.edit] at run
    split at run
    · cases run; simp [markerAt,NoteStock.deposit]
    · contradiction
  | spend i k out fee r =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := NoteStock.accepted run
    simp [NoteStock.replace,markerAt]

theorem ordered (n : Nat) (run : changes b ds = some c) :
    c.markers.reverse = b.markers.reverse ++ (positions n ds).map Prod.fst := by
  induction ds generalizing b n with
  | nil => cases run; simp [positions]
  | cons d ds ih =>
    rw [changes] at run
    cases h : NoteStock.edit b d with
    | none => simp [h] at run
    | some a =>
      rw [h] at run
      rw [positions, List.map_append, ih (n+d.appends) run, markOne n h,List.append_assoc]

theorem inRange (n : Nat) {k pos : Nat} (seen : (k,pos) ∈ positions n ds) :
    n ≤ pos ∧ pos < n + count ds := by
  induction ds generalizing n with
  | nil => simp [positions] at seen
  | cons d ds ih =>
    rw [positions,List.mem_append] at seen
    have more : count (d :: ds) = d.appends + count ds := rfl
    rw [more]
    cases seen with
    | inl here =>
      cases d <;> simp [markerAt] at here
      simp [Change.appends,here]
      omega
    | inr after =>
      obtain ⟨low,high⟩ := ih _ after
      omega

theorem markerAppend {n : Nat} {i k out fee : Nat} {r : NoteStock.Note} :
    (k,n + count ds) ∈ positions n (ds ++ .spend i k out fee r :: es) := by
  rw [concatenate,positions]
  simp [markerAt]

theorem markerOrder {xs rs q} (t : Trace xs rs q) :
    (positions 0 (events rs)).map Prod.fst = q.book.markers.reverse ∧
    count (events rs) = q.book.issued.length := by
  constructor
  · exact (ordered 0 t.notes).symm
  · simpa [NoteStock.empty] using (appended NoteStock.origin t.notes).symm

theorem markerUnique {xs rs q} (t : Trace xs rs q) :
    ((positions 0 (events rs)).map Prod.fst).Nodup := by
  rw [(markerOrder t).1]
  exact (List.reverse_perm _).nodup_iff.mpr t.sound.unique

#print axioms countAdd
#print axioms concatenate
#print axioms appended
#print axioms markOne
#print axioms ordered
#print axioms inRange
#print axioms markerAppend
#print axioms markerOrder
#print axioms markerUnique

end Ghost.PrivateSettlement
