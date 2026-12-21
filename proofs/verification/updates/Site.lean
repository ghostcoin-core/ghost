namespace Ghost.Updates

/-- A row from a canonical manifest. The label is the digest of the
    corresponding file. Only the web app's exact checkpoint path rotates. -/
abbrev Rows := List (String × Nat)

structure Site where
  web : Bool
  rows : Rows
  config : Nat
  deriving DecidableEq

def fixedRows (web : Bool) (rows : Rows) : Rows :=
  rows.filter fun r => !(web && r.1 == "pin.json")

def policy (s : Site) (publisher : Nat) :=
  (s.web, s.config, fixedRows s.web s.rows, publisher)

def atPath (name : String) (xs : Rows) := xs.filter fun r => r.1 == name

private theorem selectFixed (web : Bool) (name : String) (xs : Rows)
    (keep : web = false ∨ name ≠ "pin.json") :
    atPath name (fixedRows web xs) = atPath name xs := by
  unfold atPath fixedRows
  rw [List.filter_filter]
  apply congrArg (fun p => xs.filter p)
  funext r
  by_cases eq : r.1 = name
  · rcases keep with off|ne
    · simp [off]
    · simp [eq, ne]
  · simp [eq]

/-- Run labels identify the repository, workflow, branch, revision,
    event, runner, run and attempt together. Equality of the full file
    list and configuration models the verified pair of subjects.
    Assume binding of all compared digests on these inputs. -/
structure Statement where
  run : Nat
  site : Site
  deriving DecidableEq

def canPublish (run : Nat) (signed : Statement) (view : Site)
    (enrolled : Site) (tools expected : Nat) : Prop :=
  signed.run = run ∧ signed.site = view ∧ policy view tools = policy enrolled expected

instance (r : Nat) (s : Statement) (a b : Site) (x y : Nat) :
    Decidable (canPublish r s a b x y) := by unfold canPublish; infer_instance

/-- The handoff binds the complete manifest (including any checkpoint)
    and serving configuration for this attempt. Each fixed path has the
    enrolled ordered contents, including absence or multiplicity. -/
theorem heldThroughHandoff {r tools expected : Nat} {s : Statement} {a b : Site}
    (ok : canPublish r s a b tools expected) :
    s.run = r ∧ s.site = a ∧ a.web = b.web ∧ a.config = b.config ∧ tools = expected ∧
    ∀ name, (b.web = false ∨ name ≠ "pin.json") →
      atPath name a.rows = atPath name b.rows := by
  obtain ⟨run, signed, pin⟩ := ok
  simp only [policy, Prod.mk.injEq] at pin
  obtain ⟨web, config, files, publisher⟩ := pin
  refine ⟨run, signed, web, config, publisher, ?_⟩
  intro name kept
  rw [web] at files
  rw [← selectFixed b.web name a.rows kept, files, selectFixed b.web name b.rows kept]

/-- An arbitrary sequence of accepted refreshes preserves all fixed
    paths of the initial release, even if the current site becomes the
    reference for the next refresh. Each attempt has its own evidence. -/
inductive Refresh : Site → Site → Prop where
  | start (s : Site) : Refresh s s
  | next {s a b : Site} {r x y : Nat} {attestation : Statement} :
      Refresh s a → canPublish r attestation b a x y → Refresh s b

theorem acrossRefreshes {a b : Site} (log : Refresh a b) :
    b.web = a.web ∧ b.config = a.config ∧
    ∀ name, (a.web = false ∨ name ≠ "pin.json") →
      atPath name b.rows = atPath name a.rows := by
  induction log with
  | start => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | next _ ok ih =>
    obtain ⟨_, _, site, config, _, files⟩ := heldThroughHandoff ok
    obtain ⟨web, header, prior⟩ := ih
    refine ⟨site.trans web, config.trans header, ?_⟩
    intro name keep
    exact (files name (by rw [web]; exact keep)).trans (prior name keep)

end Ghost.Updates

#print axioms Ghost.Updates.heldThroughHandoff
#print axioms Ghost.Updates.acrossRefreshes
