import RoutingLayout

namespace Ghost.Routing

theorem previousFirst (s : Snapshots) (root : Root) (found : s.previous = some root) :
    parentRoot s = root := by
  simp [parentRoot, found]

theorem fallbackHeader (s : Snapshots) (missing : s.previous = none) :
    parentRoot s = s.lookup.getD .zero := by
  simp [parentRoot, missing]

theorem skipIff (err : Err) (s : Snapshots) :
    skip err s = true ↔ (flags err).known = true ∧
      (s.enabled = false ∨ s.current = true ∨ parentRoot s = .absent) := by
  cases hk : (flags err).known <;> cases he : s.enabled <;>
    cases hc : s.current <;> cases hp : parentRoot s <;> simp [skip, hk, he, hc, hp]

theorem skipRequiresKnown (err : Err) (s : Snapshots) (h : skip err s = true) :
    (flags err).known = true := ((skipIff err s).mp h).1

theorem cleanNeverSkipped (s : Snapshots) : skip none s = false := rfl

theorem knownWithoutSnapshots (err : Err) (s : Snapshots) (known : (flags err).known = true)
    (off : s.enabled = false) : skip err s = true :=
  (skipIff err s).mpr ⟨known, Or.inl off⟩

theorem knownCurrentLayer (err : Err) (s : Snapshots) (known : (flags err).known = true)
    (present : s.current = true) : skip err s = true :=
  (skipIff err s).mpr ⟨known, Or.inr (Or.inl present)⟩

theorem missingLayer (err : Err) (s : Snapshots) (known : (flags err).known = true)
    (enabled : s.enabled = true) (missing : s.current = false) :
    skip err s = true ↔ parentRoot s = .absent := by
  simp [skipIff, known, enabled, missing]

theorem gapRequiresProcessing (err : Err) (s : Snapshots)
    (enabled : s.enabled = true) (missing : s.current = false)
    (parent : parentRoot s = .present) : skip err s = false := by
  simp [skip, enabled, missing, parent]

theorem zeroRequiresProcessing (err : Err) (s : Snapshots)
    (enabled : s.enabled = true) (missing : s.current = false)
    (parent : parentRoot s = .zero) : skip err s = false := by
  simp [skip, enabled, missing, parent]

theorem unresolvedParent (err : Err) (s : Snapshots)
    (enabled : s.enabled = true) (missing : s.current = false)
    (first : s.previous = none) (unknown : s.lookup = none) : skip err s = false := by
  apply zeroRequiresProcessing err s enabled missing
  simp [fallbackHeader s first, unknown]

theorem clockWindow (t : Timing) :
    (deadline t).toNat = (t.clock.toNat + 30) % 2 ^ 64 := by
  simp [deadline, UInt64.toNat_add]

theorem admittedIff (t : Timing) :
    admission t = .enqueue ↔ t.stamp ≤ deadline t ∧ t.zeroDifficulty = false := by
  by_cases h : t.stamp > deadline t
  · simp [admission, h, UInt64.not_le.mpr h]
  · cases hz : t.zeroDifficulty <;> simp [admission, h, hz, UInt64.not_lt.mp h]

theorem rejectedFirst (t : Timing) (late : deadline t < t.stamp) :
    admission t = .reject (.late t.stamp (deadline t)) := by
  simp [admission, late]

theorem zeroDifficulty (t : Timing) (timely : t.stamp ≤ deadline t)
    (zero : t.zeroDifficulty = true) : admission t = .ignore := by
  simp [admission, zero, UInt64.not_lt.mpr timely]

theorem limitInclusive (t : Timing) (edge : t.stamp = deadline t)
    (nonzero : t.zeroDifficulty = false) : admission t = .enqueue :=
  (admittedIff t).mpr ⟨by rw [edge]; exact UInt64.le_refl _, nonzero⟩

end Ghost.Routing

#print axioms Ghost.Routing.previousFirst
#print axioms Ghost.Routing.fallbackHeader
#print axioms Ghost.Routing.skipIff
#print axioms Ghost.Routing.skipRequiresKnown
#print axioms Ghost.Routing.cleanNeverSkipped
#print axioms Ghost.Routing.knownWithoutSnapshots
#print axioms Ghost.Routing.knownCurrentLayer
#print axioms Ghost.Routing.missingLayer
#print axioms Ghost.Routing.gapRequiresProcessing
#print axioms Ghost.Routing.zeroRequiresProcessing
#print axioms Ghost.Routing.unresolvedParent
#print axioms Ghost.Routing.clockWindow
#print axioms Ghost.Routing.admittedIff
#print axioms Ghost.Routing.rejectedFirst
#print axioms Ghost.Routing.zeroDifficulty
#print axioms Ghost.Routing.limitInclusive
