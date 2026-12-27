import Std

namespace Ghost.Updates

/-- The five named SHA-256 values after signature verification and shape
    checks. Values are opaque identifiers. Equality represents equal digests.
    We assume the chosen repository, workflow, ref and full source revision
    have been independently bound to the authenticated statements.
    Metadata is an equality label for all additional fields of the sorted
    subject objects, so comparing records accounts for jq's full equality. -/
structure SourceHashes where
  darwinAMD : Nat
  darwinARM : Nat
  linuxAMD : Nat
  linuxARM : Nat
  archive : Nat
  metadata : Nat
  deriving DecidableEq

inductive SourceTarget where
  | darwinAMD | darwinARM | linuxAMD | linuxARM

def targetHash (h : SourceHashes) : SourceTarget → Nat
  | .darwinAMD => h.darwinAMD
  | .darwinARM => h.darwinARM
  | .linuxAMD => h.linuxAMD
  | .linuxARM => h.linuxARM

-- The flag records whether this was a push. A malformed subject list
-- contributes no row. Each input row has exactly the five names above.
abbrev SourceRows := List (Bool × SourceHashes)

def forArchive (archive : Nat) (rows : SourceRows) : List SourceHashes :=
  (rows.filter fun r => r.1 && decide (r.2.archive = archive)).map Prod.snd

def oneRecord (rows : List SourceHashes) : Option SourceHashes :=
  match rows with
  | [] => none
  | r :: rs => if rs.all (fun s => decide (s = r)) then some r else none

def selectSource (archive : Nat) (rows : SourceRows) : Option SourceHashes :=
  oneRecord (forArchive archive rows)

def matchesBuild (archive : Nat) (rows : SourceRows) (target : SourceTarget)
    (actual : Nat) : Bool :=
  match selectSource archive rows with
  | none => false
  | some record => decide (targetHash record target = actual)

variable {archive actual : Nat} {rows : SourceRows} {x y : SourceHashes}

theorem eligibleRecord : x ∈ forArchive archive rows ↔
    (true, x) ∈ rows ∧ x.archive = archive := by
  simp [forArchive]

theorem oneRecordIff {rs : List SourceHashes} :
    oneRecord rs = some x ↔ x ∈ rs ∧ ∀ r ∈ rs, r = x := by
  cases rs with
  | nil => simp [oneRecord]
  | cons r rs =>
    simp only [oneRecord, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro ok
      split at ok
      · next all =>
        have := Option.some.inj ok
        subst x
        exact ⟨by simp, by simpa using all⟩
      · contradiction
    · rintro ⟨_, all⟩
      have := all r (by simp)
      subst x
      exact if_pos (fun t ht => all t (by simp [ht]))

/-- One complete push record for this archive is necessary. Duplicates
    are harmless exactly when all five digests and their metadata agree. -/
theorem selectedRecord : selectSource archive rows = some x ↔
    (true, x) ∈ rows ∧ x.archive = archive ∧
      ∀ r, (true, r) ∈ rows → r.archive = archive → r = x := by
  simp only [selectSource, oneRecordIff, eligibleRecord]
  constructor
  · rintro ⟨⟨row, eq⟩, all⟩
    exact ⟨row, eq, fun r hr ha => all r ⟨hr, ha⟩⟩
  · rintro ⟨row, eq, all⟩
    exact ⟨⟨row, eq⟩, fun r h => all r h.1 h.2⟩

theorem receiptConflict (hx : (true, x) ∈ rows) (hy : (true, y) ∈ rows)
    (ax : x.archive = archive) (ay : y.archive = archive) (diff : x ≠ y) :
    selectSource archive rows = none := by
  cases eq : selectSource archive rows with
  | none => rfl
  | some z =>
    have agree := (selectedRecord.mp eq).2.2
    exact False.elim (diff ((agree x hx ax).trans (agree y hy ay).symm))

theorem checkedBuild {target : SourceTarget} :
    matchesBuild archive rows target actual = true ↔
      ∃ r, selectSource archive rows = some r ∧ targetHash r target = actual := by
  cases eq : selectSource archive rows <;> simp [matchesBuild, eq]

theorem sameTarget {target : SourceTarget} {other : Nat}
    (a : matchesBuild archive rows target actual = true)
    (b : matchesBuild archive rows target other = true) : actual = other := by
  obtain ⟨x, hx, ex⟩ := checkedBuild.mp a
  obtain ⟨y, hy, ey⟩ := checkedBuild.mp b
  have := Option.some.inj (hx.symm.trans hy)
  subst y
  exact ex.symm.trans ey

end Ghost.Updates

#print axioms Ghost.Updates.eligibleRecord
#print axioms Ghost.Updates.oneRecordIff
#print axioms Ghost.Updates.selectedRecord
#print axioms Ghost.Updates.receiptConflict
#print axioms Ghost.Updates.checkedBuild
#print axioms Ghost.Updates.sameTarget
