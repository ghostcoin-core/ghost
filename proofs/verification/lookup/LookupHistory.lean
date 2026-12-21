import LookupKey

namespace Ghost.Lookup
open Opening
open Links

-- A tag need not be unique. Each successful append inserts its pair
-- into a fresh index position one above the global leaf position.
inductive History : Index → Prop where
  | start : History (sentinel 0)
  | put {ix lo t p old} (prev : History ix) (valid : legalTag t) (ok : fits p)
      (step : Insertion ix lo (p+1) (key t p) old) :
      History (insertCell ix lo (p+1) (key t p) 0 old)

variable {ix : Index} {t p i j x : Nat} {c : Cell}

-- A mathematical occupancy map for this index alone. Lookup tags have
-- no on-chain spent-marker slots.
theorem shadow (history : History ix) : ∃ s, Indexed Spend.coinAccount s ix := by
  induction history with
  | start => exact ⟨_,.start 0⟩
  | @put ix lo t p old _ _ _ step ih =>
    obtain ⟨s,hist⟩ := ih
    have free := ((indexAgreement hist).absent _ step.range).mp
      ⟨lo,old,step.before,step.inside⟩
    have nz : (markerSlot Spend.coinAccount (key t p)).2 ≠ 0 := by
      intro e
      have eq := congrArg BitVec.toNat e
      have bad : key t p = 0 := by
        simpa only [markerSlot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt step.range.2] using eq
      exact Nat.ne_of_gt step.range.1 bad
    obtain ⟨s',mark⟩ : ∃ next, Spend.markSpent s (markerSlot Spend.coinAccount (key t p)) =
        some next := by
      unfold vacant at free
      simp [Spend.markSpent,free]
      exact nz
    exact ⟨s',.write hist step mark (fun _ _ => Iff.rfl)⟩

theorem linked (history : History ix) : Chain ix := by
  obtain ⟨_,hist⟩ := shadow history
  exact allLinked hist

theorem noOmission (history : History ix) (atLow : ix i = some c)
    (found : Links.Entry ix j x) (after : c.key < x) :
    c.key < c.next ∧ c.next ≤ x ∧ Links.Entry ix c.nextIndex c.next := by
  obtain ⟨_,hist⟩ := shadow history
  exact toward hist atLow found after

theorem canonical (history : History ix) (found : Links.Entry ix i x) :
    (x = 0 ∧ i = 0) ∨
    (legalTag (tag x) ∧ fits (pos x) ∧ x = key (tag x) (pos x) ∧ i = pos x + 1) := by
  induction history with
  | start =>
    obtain ⟨b,atI,rfl⟩ := found
    unfold sentinel at atI
    split at atI
    · cases atI; exact Or.inl ⟨rfl,by assumption⟩
    · contradiction
  | @put ix lo t p old _ valid ok step ih =>
    obtain ⟨b,atI,rfl⟩ := found
    unfold insertCell at atI
    split at atI
    next h =>
      cases atI
      right
      dsimp
      rw [tagKey ok,posKey ok]
      exact ⟨valid,ok,rfl,h⟩
    split at atI
    next h =>
      cases atI; subst i
      exact ih ⟨old,step.before,rfl⟩
    exact ih ⟨b,atI,rfl⟩

theorem zeroLink (history : History ix) (e : ix i = some c) :
    tag c.next = 0 ↔ c.next = 0 ∧ c.nextIndex = 0 := by
  have next := ((linked history).linked i c e).2.2
  constructor
  · intro h
    rcases canonical history next with answer | valid
    · exact answer
    · exact (Nat.ne_of_gt valid.1.1 h).elim
  · rintro ⟨h,_⟩
    rw [h]; rfl

theorem indexPosition (history : History ix) (found : Links.Entry ix i (key t p))
    (valid : legalTag t) (ok : fits p) : i = p + 1 := by
  rcases canonical history found with sentinelCase | good
  · exact (Nat.ne_of_gt (boundedKey valid ok).1 sentinelCase.1).elim
  · rw [good.2.2.2,posKey ok]

end Ghost.Lookup

#print axioms Ghost.Lookup.shadow
#print axioms Ghost.Lookup.linked
#print axioms Ghost.Lookup.noOmission
#print axioms Ghost.Lookup.canonical
#print axioms Ghost.Lookup.zeroLink
#print axioms Ghost.Lookup.indexPosition
