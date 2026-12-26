import AncestorLayout

namespace Ghost.Ancestors
open Ghost.Routing

def Through (m : Search) (b : Link) : Prop :=
  b.available = false ∧ b.recoverable = false ∧ (m == .blocks && b.stopAfterLookup) = false

def Anchor (b : Link) : Prop :=
  b.available = true ∨ (b.recoverable = true ∧ b.restoreError = none)

def checks (m : Search) (pre : List Link) : List Action :=
  pre.flatMap fun b => [.state b.block.key, .parent m (predecessor b.block)]

def access (b : Link) : List Action :=
  [.state b.block.key] ++ (if b.available then [] else [.restore b.block.key])

theorem stateFirst (m : Search) (b : Link) (older : List Link) (present : b.available = true) :
    locate m (b :: older) = ⟨[.state b.block.key], .found b.block.key []⟩ := by
  rw [locate, if_pos present]
  rfl

theorem restoreFirst (m : Search) (b : Link) (older : List Link)
    (absent : b.available = false) (recoverable : b.recoverable = true) :
    locate m (b :: older) = ⟨[.state b.block.key, .restore b.block.key],
      match b.restoreError with
      | some err => .failed err
      | none => .found b.block.key []⟩ := by
  rw [locate, if_neg (by simp [absent]), if_pos recoverable]
  rfl

theorem stepThrough (m : Search) (b : Link) (older : List Link) (h : Through m b) :
    locate m (b :: older) =
      log [.state b.block.key, .parent m (predecessor b.block)] (remember b (locate m older)) := by
  obtain ⟨absent, unavailable, proceed⟩ := h
  rw [locate, if_neg (by simp [absent]), if_neg (by simp [unavailable]),
    if_neg (by simp [proceed])]
  rfl

theorem stopDuringWalk (b : Link) (older : List Link) (absent : b.available = false)
    (cold : b.recoverable = false) (stop : b.stopAfterLookup = true) :
    locate .blocks (b :: older) =
      ⟨[.state b.block.key, .parent .blocks (predecessor b.block)], .failed interrupted⟩ := by
  simp [locate, absent, cold, stop, log]

theorem walkPrefix (m : Search) (pre older : List Link)
    (traverse : ∀ b ∈ pre, Through m b) :
    let rest := locate m older
    locate m (pre ++ older) =
      ⟨checks m pre ++ rest.actions, match rest.out with
        | .found key pending => .found key (pre ++ pending)
        | other => other⟩ := by
  induction pre with
  | nil =>
    simp [checks]
    rcases locate m older with ⟨acts, out⟩
    cases out <;> rfl
  | cons b pre ih =>
    have go := traverse b (by simp)
    have next := ih (fun a h => traverse a (by simp [h]))
    rw [List.cons_append, stepThrough _ _ _ go, next]
    cases h : (locate m older).out <;> simp [log, remember, checks, h]

-- No query, recovery or replay observation from the older suffix
-- affects the closest usable state.
theorem nearest (m : Search) (pre : List Link) (anchor : Link) (older : List Link)
    (traverse : ∀ b ∈ pre, Through m b) (usable : Anchor anchor) :
    locate m (pre ++ anchor :: older) =
      ⟨checks m pre ++ access anchor, .found anchor.block.key pre⟩ := by
  rw [walkPrefix _ _ _ traverse]
  by_cases present : anchor.available = true
  · rw [stateFirst _ _ _ present]
    simp [access, present]
  · have absent : anchor.available = false := by simpa using present
    obtain ⟨can, ok⟩ := Or.resolve_left usable present
    rw [restoreFirst _ _ _ absent can]
    simp [access, absent, ok]

theorem ranOut (m : Search) (path : List Link) (cold : ∀ b ∈ path, Through m b) :
    locate m path = ⟨checks m path, .lost⟩ := by
  simpa [locate] using walkPrefix m path [] cold

theorem restoreFailure (m : Search) (pre : List Link) (anchor : Link) (older : List Link)
    (err : Fault) (traverse : ∀ b ∈ pre, Through m b)
    (absent : anchor.available = false) (can : anchor.recoverable = true)
    (failed : anchor.restoreError = some err) :
    locate m (pre ++ anchor :: older) =
      ⟨checks m pre ++ access anchor, .failed err⟩ := by
  rw [walkPrefix _ _ _ traverse, restoreFirst _ _ _ absent can]
  simp [failed, access, absent]

theorem foundIff (m : Search) (path : List Link) (key : Key) (pending : List Link) :
    (locate m path).out = .found key pending ↔
      ∃ anchor older, path = pending ++ anchor :: older ∧ anchor.block.key = key ∧
        Anchor anchor ∧ ∀ b ∈ pending, Through m b := by
  constructor
  · induction path generalizing pending with
    | nil => simp [locate]
    | cons b older ih =>
      intro result
      by_cases usable : Anchor b
      · have here := nearest m [] b older (by simp) usable
        simp only [List.nil_append] at here
        rw [here] at result
        cases result
        exact ⟨b, older, rfl, rfl, usable, by simp⟩
      have absent : b.available = false := by
        cases h : b.available
        · rfl
        · exact (usable (Or.inl h)).elim
      have cold : b.recoverable = false := by
        cases h : b.recoverable
        · rfl
        · rw [restoreFirst _ _ _ absent h] at result
          cases e : b.restoreError with
          | none => exact (usable (Or.inr ⟨h, e⟩)).elim
          | some err => simp [e] at result
      have go : Through m b := by
        refine ⟨absent, cold, ?_⟩
        cases h : (m == .blocks && b.stopAfterLookup)
        · rfl
        · simp [locate, log, absent, cold, h] at result
      rw [stepThrough _ _ _ go] at result
      cases rest : (locate m older).out with
      | lost => simp [log, remember, rest] at result
      | failed err => simp [log, remember, rest] at result
      | found other xs =>
        simp [log, remember, rest] at result
        obtain ⟨rfl, rfl⟩ := result
        obtain ⟨anchor, tail, path, key, usable, all⟩ := ih xs rest
        refine ⟨anchor, tail, by rw [path, List.cons_append], key, usable, ?_⟩
        simpa using And.intro go all
  · rintro ⟨anchor, older, rfl, rfl, usable, all⟩
    rw [nearest _ _ _ _ all usable]

end Ghost.Ancestors

#print axioms Ghost.Ancestors.stateFirst
#print axioms Ghost.Ancestors.restoreFirst
#print axioms Ghost.Ancestors.stepThrough
#print axioms Ghost.Ancestors.stopDuringWalk
#print axioms Ghost.Ancestors.walkPrefix
#print axioms Ghost.Ancestors.nearest
#print axioms Ghost.Ancestors.ranOut
#print axioms Ghost.Ancestors.restoreFailure
#print axioms Ghost.Ancestors.foundIff
