import Publication

namespace Ghost.RootBatch
open Ghost.Opening

inductive History (K : Hash) (initial : Disk) : Disk → Prop
  | start : History K initial initial
  | step {d t f mode} (past : History K initial d) (b : Batch d f mode t)
      (src : d.blocks = f.before) (base : 0 < f.stem.length)
      (valid : mode ≠ .abort → Incoming d.view K f.stem [] f.fresh) : History K initial t

variable {K : Hash} {a d : Disk} {s : Spend.Store} {u : Use}

theorem erasure (h : Checked K a.view) (hist : History K a d) :
    Replacements K a.view d.view := by
  induction hist with
  | start => exact .start
  | step _ b src base valid ih =>
    rw [project b (checkedAlways h ih).index src base]
    exact .step ih (allowed b src base) valid

theorem trustworthy (h : Checked K a.view) (hist : History K a d) :
    Checked K d.view := checkedAlways h (erasure h hist)

theorem stillFinite (h : Finite a.cells) (hist : History K a d) : Finite d.cells := by
  induction hist with
  | start => exact h
  | step _ b _ _ _ ih => exact staysFinite b ih

theorem preciseLookup (h : Checked K a.view) (hist : History K a d)
    {stem rest : List Block} (src : d.blocks = stem ++ rest)
    (base : 0 < stem.length) (side : List Block) (q : Query) :
    d.view.permits stem side q = true ↔ ∃ b ∈ stem ++ side, b.header q.kind = some q.root :=
  selectedRoot (trustworthy h hist).index src base q

theorem notSelected (h : Checked K a.view) (hist : History K a d)
    {stem rest : List Block} (src : d.blocks = stem ++ rest)
    (base : 0 < stem.length) (side : List Block) (q : Query)
    (absent : ∀ b ∈ stem ++ side, b.header q.kind ≠ some q.root) :
    d.view.permits stem side q = false := by
  cases ans : d.view.permits stem side q with
  | false => rfl
  | true =>
    obtain ⟨b,inside,eq⟩ := (preciseLookup h hist src base side q).mp ans
    exact False.elim (absent b inside eq)

theorem beforeUse (h : Checked K a.view) (hist : History K a d)
    (win : u ∈ (d.view.result s).2) :
    Verified K u ∧ ∃ left b right, d.blocks = left ++ b :: right ∧ Entry.attempt u ∈ b.entries ∧
      ∃ prev ∈ left, prev.header u.kind = some (u.packet.digest nodeRoot) :=
  retainedOrigin h (erasure h hist) win

theorem onlyOnce (h : Checked K a.view) (hist : History K a d) (i : Input)
    (stable : Stable (i.slot K) s (events d.blocks)) :
    Spend.used s (i.slot K) + (uses i (d.view.result s).2).length ≤ 1 :=
  oneAfterReorg h (erasure h hist) i stable

theorem excludesRelease {i : Input} {x m} (h : Checked K a.view) (hist : History K a d)
    (stable : Stable (i.slot K) s (events d.blocks))
    (revoked : HasLog i s (events d.blocks) nodeRevoke x m) :
    ¬ ∃ y n, HasLog i s (events d.blocks) nodeRelease y n :=
  noReleaseAfterReorg h (erasure h hist) stable revoked

theorem invisibleRows (d : Disk) (f : Fork) (xs ys : List Edit) :
    (install d f xs false).view = (install d f ys false).view := rfl

theorem cannotUseIncomplete (d : Disk) (f : Fork) (xs : List Edit) (next : Fork) (t : Disk) :
    ¬Batch (install d f xs false) next .incremental t := by
  intro h
  cases h with
  | incremental ready _ => contradiction

theorem committedOrAbandoned {t f mode} (b : Batch d f mode t) :
    t = d ∨ t.blocks = f.after := by
  cases b with
  | abandon => exact Or.inl rfl
  | _ => exact Or.inr rfl

theorem rebuildSame (finite : Finite a.cells) (hist : History K a d) (positive : 0 < d.blocks.length) :
    ∃ t, History K a t ∧ t.blocks = d.blocks ∧ t.ready = true ∧ t.cells = rebuild d.blocks ∧
      ∀ s, t.view.result s = d.view.result s := by
  let f : Fork := ⟨d.blocks,[],[]⟩
  have initial : d.blocks = f.before := (List.append_nil _).symm
  have final : f.after = d.blocks := List.append_nil _
  obtain ⟨t,b,ready,same,eq⟩ := recover (stillFinite finite hist) f
  rw [final] at same eq
  refine ⟨t,.step hist b initial positive (fun _ => ?_),same,ready,eq,?_⟩
  · exact trivial
  · intro s
    simp only [Disk.view,View.result,same]

end Ghost.RootBatch

#print axioms Ghost.RootBatch.erasure
#print axioms Ghost.RootBatch.trustworthy
#print axioms Ghost.RootBatch.stillFinite
#print axioms Ghost.RootBatch.preciseLookup
#print axioms Ghost.RootBatch.notSelected
#print axioms Ghost.RootBatch.beforeUse
#print axioms Ghost.RootBatch.onlyOnce
#print axioms Ghost.RootBatch.excludesRelease
#print axioms Ghost.RootBatch.invisibleRows
#print axioms Ghost.RootBatch.cannotUseIncomplete
#print axioms Ghost.RootBatch.committedOrAbandoned
#print axioms Ghost.RootBatch.rebuildSame
