import NoteDelta

namespace Ghost.NoteStock

def changes : Book → List Change → Option Book
  | b, [] => some b
  | b, d :: ds => (edit b d).bind fun c => changes c ds

variable {a b c : Book} {ds es : List Change} {i k out fee : Nat} {r : Note}

theorem compose (b : Book) (ds es : List Change) :
    changes b (ds ++ es) = (changes b ds).bind (fun c => changes c es) := by
  induction ds generalizing b with
  | nil => rfl
  | cons d ds ih =>
    rw [List.cons_append,changes,changes]
    cases h : edit b d with
    | none => rfl
    | some t => exact ih t

theorem cut (ok : changes a (ds ++ es) = some c) :
    ∃ b, changes a ds = some b ∧ changes b es = some c := by
  rw [compose] at ok
  cases h : changes a ds with
  | none => simp [h] at ok
  | some t =>
    rw [h] at ok
    exact ⟨t,rfl,ok⟩

theorem valid (ok : Sound a) (run : changes a ds = some b) : Sound b := by
  induction ds generalizing a with
  | nil => cases run; exact ok
  | cons d ds ih =>
    rw [changes] at run
    cases h : edit a d with
    | none => simp [h] at run
    | some t =>
      rw [h] at run
      exact ih (step ok h).valid run

theorem account (ok : Sound a) (run : changes a ds = some b) :
    balance a.live + (ds.map Change.gain).sum = balance b.live + (ds.map Change.cost).sum := by
  induction ds generalizing a with
  | nil => cases run; rfl
  | cons d ds ih =>
    rw [changes] at run
    cases h : edit a d with
    | none => simp [h] at run
    | some t =>
      rw [h] at run
      have one := step ok h
      have later := ih one.valid run
      have first := one.exactValue
      simp only [List.map_cons,List.sum_cons]
      omega

theorem exactBalance (run : changes empty ds = some b) :
    (ds.map Change.gain).sum = balance b.live + (ds.map Change.cost).sum := by
  simpa [empty,balance] using account origin run

theorem everyPrefix (ok : changes empty (ds ++ es) = some c) :
    (ds.map Change.cost).sum ≤ (ds.map Change.gain).sum := by
  obtain ⟨_,run,_⟩ := cut ok
  rw [exactBalance run]
  exact Nat.le_add_left _ _

theorem persists (ok : Sound a) (run : changes a ds = some b) :
    (∀ i, i ∈ a.used → i ∈ b.used) ∧ (∀ k, k ∈ a.markers → k ∈ b.markers) ∧
    (∀ n, n ∈ a.issued → n ∈ b.issued) := by
  induction ds generalizing a with
  | nil => cases run; exact ⟨fun _ p => p,fun _ p => p,fun _ p => p⟩
  | cons d ds ih =>
    rw [changes] at run
    cases h : edit a d with
    | none => simp [h] at run
    | some t =>
      rw [h] at run
      have one := step ok h
      obtain ⟨u,m,s⟩ := ih one.valid run
      exact ⟨fun i p => u i (one.retained i p),fun k p => m k (one.remembered k p),
        fun n p => s n (one.earlier n p)⟩

theorem singleUse (ok : Sound a) (first : edit a (.spend i k out fee r) = some b)
    (later : changes b ds = some c) (j l pay cost : Nat) (next : Note) :
    edit c (.spend i l pay cost next) = none ∧ edit c (.spend j k pay cost next) = none := by
  have sb := (step ok first).valid
  obtain ⟨used,marked,_⟩ := persists sb later
  obtain ⟨u,m,_⟩ := recorded first
  exact ⟨noReplay (valid sb later) (used i u), markerTaken (marked k m)⟩

theorem failureStops (bad : changes a ds = none) (es : List Change) :
    changes a (ds ++ es) = none := by rw [compose,bad]; rfl

#print axioms compose
#print axioms cut
#print axioms valid
#print axioms account
#print axioms exactBalance
#print axioms everyPrefix
#print axioms persists
#print axioms singleUse
#print axioms failureStops

end Ghost.NoteStock
