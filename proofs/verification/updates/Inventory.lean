namespace Ghost.Updates

/-- Each name in the fixed local inventory has one measured length and
    SHA-256 label. A hosting upload ID is a separate identity. -/
structure Asset where
  name : String
  size : Nat
  digest : Nat
  deriving DecidableEq

def Asset.subject (a : Asset) := (a.name, a.digest)
abbrev Upload := Asset × Nat

structure Publication where
  expected : List Asset
  draft : List Upload
  live : List Upload
  signed : List (String × Nat)
  revision : Nat
  tagRevision : Nat
  signedRevision : Nat
  immutable : Bool

/-- Draft and live API rows have already been sorted by name. The signed
    subjects can arrive in any order. Permutation preserves multiplicity.
    Revision labels identify repository, lightweight tag and commit together. -/
def recordedPublication (p : Publication) := decide (
  (p.expected.map Asset.name).Nodup ∧
  p.draft.map Prod.fst = p.expected ∧ p.live.map Prod.fst = p.expected ∧
  (p.draft.map Prod.snd).Nodup ∧ p.live.map Prod.snd = p.draft.map Prod.snd ∧
  p.signed.Perm (p.expected.map Asset.subject) ∧ p.tagRevision = p.revision ∧
  p.signedRevision = p.revision ∧ p.immutable = true)

private theorem sameUploads {xs ys : List Upload}
    (files : xs.map Prod.fst = ys.map Prod.fst) (ids : xs.map Prod.snd = ys.map Prod.snd) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using files.symm
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at files ids
      rw [Prod.ext files.1 ids.1, ih files.2 ids.2]

private theorem uniqueLabel {α β : Type} {f : α → β} {xs : List α} {a b : α}
    (unique : (xs.map f).Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (eq : f a = f b) : a = b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp ha with rfl | left <;> rcases List.mem_cons.mp hb with rfl | right
    · rfl
    · exact False.elim (unique.1 (List.mem_map.mpr ⟨b,right,eq.symm⟩))
    · exact False.elim (unique.1 (List.mem_map.mpr ⟨a,left,eq⟩))
    · exact ih unique.2 left right

/-- Every published file is the original upload even when a different
    upload would have exactly the same bytes. Checking the tag and all
    signed subjects leaves neither unlisted nor missing subjects. -/
theorem publishedInventory {p : Publication} (ok : recordedPublication p = true) :
    p.live = p.draft ∧ p.signedRevision = p.tagRevision ∧ p.immutable = true ∧
    ∀ name digest, (name, digest) ∈ p.signed ↔
      ∃ u ∈ p.live, u.1.name = name ∧ u.1.digest = digest := by
  simp only [recordedPublication, decide_eq_true_eq] at ok
  obtain ⟨_,draft,live,_,ids,signed,tag,revision,locked⟩ := ok
  refine ⟨sameUploads (live.trans draft.symm) ids, revision.trans tag.symm, locked, ?_⟩
  intro name digest
  rw [signed.mem_iff, ← live, List.map_map, List.mem_map]
  simp only [Function.comp_apply, Asset.subject, Prod.mk.injEq]

/-- A name in any of the three records determines the same complete file.
    Neither its name nor its upload ID can point at a second live file. -/
theorem publishedByName {p : Publication} (ok : recordedPublication p = true)
    {u v : Upload} {file : Asset} {digest : Nat}
    (hu : u ∈ p.live) (hv : v ∈ p.draft) (known : file ∈ p.expected)
    (byName : u.1.name = file.name) (byUpload : v.2 = u.2 ∨ v.1.name = file.name)
    (statement : (file.name, digest) ∈ p.signed) :
    u.1 = file ∧ v = u ∧ digest = file.digest := by
  have equal := (publishedInventory ok).1
  simp only [recordedPublication, decide_eq_true_eq] at ok
  obtain ⟨names,draft,live,ids,_,signed,_⟩ := ok
  have h : u.1 ∈ p.expected := live ▸ List.mem_map_of_mem hu
  have fixed := uniqueLabel names h known byName
  have one : v.1 = file := by
    rcases byUpload with same | same
    · rw [equal] at hu
      exact (congrArg Prod.fst (uniqueLabel ids hv hu same)).trans fixed
    · have m : v.1 ∈ p.expected := draft ▸ List.mem_map_of_mem hv
      exact uniqueLabel names m known same
  have same : v = u := by
    rw [equal] at hu
    have n : (p.draft.map (fun e => e.1.name)).Nodup := by
      rw [← draft, List.map_map] at names
      exact names
    exact uniqueLabel n hv hu (congrArg Asset.name (one.trans fixed.symm))
  obtain ⟨a,member,matched⟩ := List.mem_map.mp (signed.mem_iff.mp statement)
  simp only [Asset.subject, Prod.mk.injEq] at matched
  exact ⟨fixed, same, matched.2.symm.trans (congrArg Asset.digest (uniqueLabel names member known matched.1))⟩

/-- Canonical version codes following the tag parser. A draft has neither
    a publication time nor a published status. -/
structure VersionRow where
  id : Nat
  code : Nat
  draft : Bool
  deriving DecidableEq

def draftAllowed (id code : Nat) (rows : List VersionRow) : Bool :=
  decide (0 < id ∧ 0 < code ∧ rows.filter (fun r => r.id == id) = [⟨id,code,true⟩]) &&
  (rows.filter (fun r => r.id != id)).all (fun r => decide (r.code < code))

/-- Only the selected unpublished draft can be at or above this version.
    The same version test applies to every publication mode. -/
theorem onlyMatchingDraft {id code : Nat} {rows : List VersionRow}
    (ok : draftAllowed id code rows = true) :
    ∀ r ∈ rows, code ≤ r.code ↔ r = ⟨id,code,true⟩ := by
  simp only [draftAllowed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨_,_,own⟩,prior⟩ := ok
  intro r mem
  constructor
  · intro higher
    by_cases same : r.id = id
    · have seen : r ∈ rows.filter (fun a => a.id == id) :=
        List.mem_filter.mpr ⟨mem, by simp [same]⟩
      simpa [own] using seen
    · have lower := prior r (List.mem_filter.mpr ⟨mem, by simp [same]⟩)
      omega
  · intro known
    rw [known]
    exact Nat.le_refl _

/-- Optional team policy. This additional rule applies only when the
    publisher is configured to require a separate account review. -/
def beforePublishing (id code : Nat) (rows : List VersionRow)
    (publisher builder initiator : Nat) (reviews : List Nat) : Bool :=
  draftAllowed id code rows &&
  reviews.any (fun a => decide (a ≠ publisher ∧ a ≠ builder ∧ a ≠ initiator))

theorem onlyCurrentDraft {id code p b i : Nat} {rows : List VersionRow} {approvals : List Nat}
    (ok : beforePublishing id code rows p b i approvals = true) :
    (∃ a ∈ approvals, a ≠ p ∧ a ≠ b ∧ a ≠ i) ∧
    ∀ r ∈ rows, code ≤ r.code ↔ r = ⟨id,code,true⟩ := by
  simp only [beforePublishing, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.2, onlyMatchingDraft ok.1⟩

end Ghost.Updates

#print axioms Ghost.Updates.publishedInventory
#print axioms Ghost.Updates.publishedByName
#print axioms Ghost.Updates.onlyMatchingDraft
#print axioms Ghost.Updates.onlyCurrentDraft
