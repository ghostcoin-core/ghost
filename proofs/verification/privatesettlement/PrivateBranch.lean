import PrivateOpening

namespace Ghost.PrivateSettlement

open Ghost.Opening (Holder totalOf)
open Ghost.NoteStock (balance)
open Ghost.Emission (issued)

variable {xs : List Holder} {pre left right rs ts : List Row}
  {q u v : Snapshot} {r : Row}

theorem join (xs : List Holder) (q : Snapshot) (rs ts : List Row) :
    execute xs q (rs ++ ts) = (execute xs q rs).bind fun t => execute xs t ts := by
  induction rs generalizing q with
  | nil => rfl
  | cons r rs ih =>
    rw [List.cons_append,execute,execute]
    cases h : step xs q r with
    | none => rfl
    | some t => exact ih t

theorem split (ok : execute xs q (rs ++ ts) = some u) :
    ∃ t, execute xs q rs = some t ∧ execute xs t ts = some u := by
  rw [join] at ok
  cases h : execute xs q rs with
  | none => simp [h] at ok
  | some t =>
    rw [h] at ok
    exact ⟨t,rfl,ok⟩

theorem stopped (bad : execute xs q rs = none) (ts : List Row) :
    execute xs q (rs ++ ts) = none := by rw [join,bad]; rfl

theorem forward (run : execute xs q rs = some u) :
    NoteStock.changes q.book (events rs) = some u.book := by
  induction rs generalizing q with
  | nil => cases run; rfl
  | cons r rs ih =>
    rw [execute] at run
    cases h : step xs q r with
    | none => simp [h] at run
    | some t =>
      rw [h] at run
      rw [show events (r :: rs) = delta r.job :: events rs from rfl, NoteStock.changes,
        (admitted h).2.1]
      exact ih run

theorem everyBlock {p : Quote.Parent} (keys : xs.Nodup)
    (ok : execute xs (initial p) (rs ++ ts) = some u) :
    ∃ q, execute xs (initial p) rs = some q ∧
      totalOf q.state.accounts xs + balance q.book.live + burns rs = issued .fast rs.length ∧
      q.state.pool.incoming = q.state.pool.outgoing + balance q.book.live := by
  obtain ⟨t,first,_⟩ := split ok
  exact ⟨t,first,(executed first).stock keys,(executed first).funds⟩

theorem recorded {w : Withdrawal} (spent : step xs q r = some u) (pay : r.job = .reveal w) :
    w.input ∈ u.book.used ∧ w.marker ∈ u.book.markers ∧ w.change ∈ u.book.live := by
  have edit := (admitted spent).2.1
  rw [pay] at edit
  exact NoteStock.recorded edit

theorem unavailable {w : Withdrawal} (sound : NoteStock.Sound q.book)
    (pay : r.job = .reveal w) (already : w.input ∈ q.book.used ∨ w.marker ∈ q.book.markers) :
    step xs q r = none := by
  have refuse : NoteStock.edit q.book (delta r.job) = none := by
    rw [pay]
    cases already with
    | inl h => exact NoteStock.noReplay sound h
    | inr h => exact NoteStock.markerTaken h
  simp [step,refuse]

theorem singleSpend {w other : Withdrawal} {s : Row} (path : Trace xs pre q)
    (spent : step xs q r = some u) (pay : r.job = .reveal w)
    (later : execute xs u rs = some v) (candidate : s.job = .reveal other)
    (same : w.input = other.input ∨ w.marker = other.marker) (ts : List Row) :
    execute xs v (s :: ts) = none := by
  have sound := (path.append spent).sound
  obtain ⟨used,marked,_⟩ := NoteStock.persists sound (forward later)
  obtain ⟨input,marker,_⟩ := recorded spent pay
  have refuse : other.input ∈ v.book.used ∨ other.marker ∈ v.book.markers := by
    rcases same with key | tag
    · rw [← key]; exact .inl (used _ input)
    · rw [← tag]; exact .inr (marked _ marker)
  rw [execute,unavailable (NoteStock.valid sound (forward later)) candidate refuse]
  rfl

-- A branch replacement starts at the state of the retained ancestor.
-- External fork choice supplies the two paths, independently of their length.
theorem alternative {p : Quote.Parent}
    (old : execute xs (initial p) (pre ++ left) = some u)
    (new : execute xs (initial p) (pre ++ right) = some v) :
    ∃ q, Trace xs pre q ∧ execute xs q left = some u ∧ execute xs q right = some v ∧
      NoteStock.changes q.book (events left) = some u.book ∧
      NoteStock.changes q.book (events right) = some v.book := by
  obtain ⟨q,path,l⟩ := split old
  rw [join,path,Option.bind_some] at new
  exact ⟨q,executed path,l,new,forward l,forward new⟩

theorem retainedMarkers {p : Quote.Parent}
    (base : execute xs (initial p) pre = some q)
    (new : execute xs (initial p) (pre ++ right) = some v) :
    (∀ i, i ∈ q.book.used → i ∈ v.book.used) ∧
    (∀ i, i ∈ q.book.markers → i ∈ v.book.markers) := by
  rw [join,base,Option.bind_some] at new
  obtain ⟨inputs,marks,_⟩ := NoteStock.persists (executed base).sound (forward new)
  exact ⟨inputs,marks⟩

#print axioms join
#print axioms split
#print axioms stopped
#print axioms forward
#print axioms everyBlock
#print axioms recorded
#print axioms unavailable
#print axioms singleSpend
#print axioms alternative
#print axioms retainedMarkers

end Ghost.PrivateSettlement
