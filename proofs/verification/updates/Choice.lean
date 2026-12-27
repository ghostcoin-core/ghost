import Hybrid
import Inventory

namespace Ghost.Updates

/-- A verified install can request a timer. A missing or unsupported
    service manager need not honor an opt-in. -/
def optIn (request veto : String) : Bool :=
  request == "1" && !(veto == "1")

theorem explicitChoice {request veto : String} :
    optIn request veto = true ↔ request = "1" ∧ veto ≠ "1" := by
  simp [optIn]

inductive Source where
  | publication
  | oldUpdater
  | manual
  | timer
  deriving DecidableEq, Repr

/-- Between operator changes of the schedule, a release listing alone
    cannot request installation. The previous updater cannot distinguish
    a click from a timer. The current updater checks prior enrollment
    even when invoked by hand (the existing scheduled flag). -/
def requests (daily : Bool) (events : List (Source × Decision)) : List Decision :=
  events.filterMap fun (source, d) =>
    if source = .manual ∨ (source = .timer ∧ daily = true)
    then some {d with scheduled := true} else none

theorem onlyRequested {daily : Bool} {xs : List (Source × Decision)}
    {s : State} {e : Evidence} {a : Decision}
    (h : a ∈ log e s (requests daily xs)) :
    a.scheduled = true ∧
    ∃ source d, (source, d) ∈ xs ∧ a = {d with scheduled := true} ∧
      (source = .manual ∨ (source = .timer ∧ daily = true)) := by
  obtain ⟨pre,post,eq,_⟩ := located h
  have mem : a ∈ requests daily xs := by rw [eq]; simp
  obtain ⟨⟨source,d⟩,found,choice⟩ := List.mem_filterMap.mp mem
  dsimp only at choice
  split at choice
  next allowed =>
    cases Option.some.inj choice
    exact ⟨rfl,source,d,found,rfl,allowed⟩
  next => contradiction

/-- Neither an arbitrary number of valid publications nor any legacy
    calls or timer events can move a manual node's receipt or launch code. -/
theorem manualStaysPut (e : Evidence) (s : State) (xs : List (Source × Decision))
    (quiet : ∀ x ∈ xs, x.1 ≠ .manual) :
    finish e s (requests false xs) = s ∧ log e s (requests false xs) = [] := by
  have empty : requests false xs = [] := by
    simp [requests]
    exact fun a b h => quiet (a,b) h
  rw [empty]
  exact ⟨rfl,rfl⟩

/-- For any installation settings without an effective opt-in, a service
    manager respecting the setting cannot cause a silent transition. -/
theorem withoutConsent (e : Evidence) (s : State) (xs : List (Source × Decision))
    (request veto : String) (disabled : request ≠ "1" ∨ veto = "1")
    (quiet : ∀ x ∈ xs, x.1 ≠ .manual) :
    finish e s (requests (optIn request veto) xs) = s ∧
      log e s (requests (optIn request veto) xs) = [] := by
  have off : optIn request veto = false := by
    rcases disabled with absent|overridden
    · simp [optIn, absent]
    · simp [optIn, overridden]
  rw [off]
  exact manualStaysPut e s xs quiet

/-- No sequence of calls to the updater can enroll a missing authority.
    A first install is a separate operation. -/
theorem noUpdaterEnrollment (e : Evidence) (n : Nat) (daily : Bool)
    (xs : List (Source × Decision)) :
    finish e ⟨n,none⟩ (requests daily xs) = ⟨n,none⟩ ∧
      log e ⟨n,none⟩ (requests daily xs) = [] := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases x with
    | mk source d =>
      have denied : eligible e ⟨n,none⟩ {d with scheduled := true} = false := by
        simp [eligible,ready,admits,enrolled]
      by_cases use : source = .manual ∨ (source = .timer ∧ daily = true)
      · simp only [requests,List.filterMap_cons,if_pos use,finish,List.foldl_cons,log,
          commit,runs,denied,Bool.false_and,Bool.false_eq_true,if_false] at ih ⊢
        exact ih
      · simp only [requests,List.filterMap_cons,if_neg use] at ih ⊢
        exact ih

/-- Parsed release identifiers. A successful bundle check supplies the
    signed association between this context and the exact installer. -/
structure ReleaseRef where
  version : Nat
  revision : Nat
  run : Nat
  artifact : Nat
  deriving DecidableEq

/-- Only the offline decision and draft floor are modeled here. The
    provider, staged files and complete bundle are checked separately. -/
def offlinePublication (e : Evidence) (keys : Approvals) (pin : Option Nat)
    (now signer id : Nat) (rows : List VersionRow) (expected : ReleaseRef)
    (signed : Option (ReleaseRef × Nat)) (p : Release) : Bool :=
  draftAllowed id expected.version rows &&
  decide (signed = some (expected, p.installer) ∧ p.signer = signer ∧
    p.build = expected.version) &&
  authentic (hybrid e keys) pin now p

theorem boundOfflinePublication {e : Evidence} {keys : Approvals} {pin : Option Nat}
    {now signer id : Nat} {rows : List VersionRow} {expected : ReleaseRef}
    {signed : Option (ReleaseRef × Nat)} {p : Release}
    (ok : offlinePublication e keys pin now signer id rows expected signed p = true) :
    signed = some (expected, p.installer) ∧ p.signer = signer ∧
    p.build = expected.version ∧ pin = some p.root ∧
    keys.classical p.root p.installer = true ∧ keys.hashBased p.root p.installer = true ∧
    e.releaseSigned signer p.installer = true ∧
    p.issued ≤ now ∧ now < p.issued + lifetime ∧
    ∀ r ∈ rows, expected.version ≤ r.code ↔ r = ⟨id,expected.version,true⟩ := by
  simp only [offlinePublication, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨allowed,binding,key,version⟩,verified⟩ := ok
  obtain ⟨authority,_,pair,release⟩ := both verified
  obtain ⟨left,right⟩ := (Bool.and_eq_true _ _).mp pair
  subst signer
  exact ⟨binding,rfl,version,authority,left,right,release,(fresh verified).1,
    (fresh verified).2,onlyMatchingDraft allowed⟩

end Ghost.Updates

#print axioms Ghost.Updates.explicitChoice
#print axioms Ghost.Updates.onlyRequested
#print axioms Ghost.Updates.manualStaysPut
#print axioms Ghost.Updates.withoutConsent
#print axioms Ghost.Updates.noUpdaterEnrollment
#print axioms Ghost.Updates.boundOfflinePublication
