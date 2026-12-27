import UpdateLog

namespace Ghost.Updates

/-- A root label names an ordered pair of enrolled public keys. Each
    decision refers to one complete installer and the corresponding
    member of that pair. Signature verification is an input. -/
structure Approvals where
  classical : Nat → Nat → Bool
  hashBased : Nat → Nat → Bool

def hybrid (e : Evidence) (keys : Approvals) : Evidence :=
  { e with offline := fun root file => keys.classical root file && keys.hashBased root file }

/-- A separately trusted checker releases its input bytes only on exact
    agreement with the independently obtained version and digest. -/
def bootstrap (e : Evidence) (keys : Approvals) (pin : Option Nat) (now : Nat)
    (expected hash : Nat) (p : Release) : Option Nat :=
  if authentic (hybrid e keys) pin now p && p.build == expected && e.digest p.installer == hash
  then some p.installer else none

variable {e : Evidence} {keys : Approvals} {s : State} {xs : List Decision}
  {a b : Decision} {pin : Option Nat} {now version hash file : Nat} {p : Release}

theorem exactBootstrap (ok : bootstrap e keys pin now version hash p = some file) :
    p.installer = file ∧ p.build = version ∧ e.digest file = hash ∧
    pin = some p.root ∧ keys.classical p.root file = true ∧
    keys.hashBased p.root file = true ∧ e.releaseSigned p.signer file = true ∧
    p.issued ≤ now ∧ now < p.issued + 2592000 := by
  unfold bootstrap at ok
  split at ok
  next h =>
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨approved,ver⟩,digest⟩ := h
    have sig := both approved
    have off := Bool.and_eq_true _ _ |>.mp sig.2.2.1
    cases Option.some.inj ok
    exact ⟨rfl,ver,digest,sig.1,off.1,off.2,sig.2.2.2,fresh approved⟩
  next => contradiction

/-- Across arbitrary denials, retries and partial activations, every
    actual launch still has both offline approvals under the original
    pair. Neither approval for other bytes nor changing the advertised
    release signer can replace one of them. -/
theorem enrolledTrace {r : Record} (initial : s.approval = some r)
    (run : a ∈ log (hybrid e keys) s xs) :
    a.program.root = r.root ∧ minimum s ≤ a.program.build ∧
    keys.classical r.root a.program.installer = true ∧
    keys.hashBased r.root a.program.installer = true ∧
    e.releaseSigned a.program.signer a.program.installer = true ∧
    e.pinnedAsset a.program.installer a.program.asset = true ∧
    e.archive a.program.signer a.program.asset = true := by
  obtain ⟨root,floor,_⟩ := anchored initial run
  obtain ⟨ok,_,_,archive,pinned⟩ := authenticRun run
  have sig := (both ok).2.2
  have off : keys.classical a.program.root a.program.installer = true ∧
      keys.hashBased a.program.root a.program.installer = true :=
    (Bool.and_eq_true _ _).mp sig.1
  rw [root] at off
  exact ⟨root,floor,off.1,off.2,sig.2,pinned,archive⟩

/-- If one offline authority withholds approval for every still-current
    installer using a retired signer, no continuation can run that signer,
    even if the last authorized update stopped before launch. The classical
    predicate and all release signature decisions may accept arbitrary input. -/
theorem withdrawnAfterSave (ok : eligible (hybrid e keys) s a = true)
    (saved : a.cut ≠ .before) (old : Nat)
    (retired : ∀ q : Release, e.parse q.installer = some q → q.root = a.program.root →
      q.signer = old → a.program.build ≤ q.build →
      keys.hashBased a.program.root q.installer = false)
    (run : b ∈ log (hybrid e keys) (commit (hybrid e keys) s a) xs) :
    b.program.signer ≠ old := by
  obtain ⟨floor,root⟩ := interruptedFloor ok saved run
  have valid := (authenticRun run).1
  intro used
  have parsed := decoded valid
  have no := retired b.program parsed root used floor
  have yes : keys.hashBased b.program.root b.program.installer = true :=
    ((Bool.and_eq_true _ _).mp (both valid).2.2.1).2
  rw [root,no] at yes
  contradiction

end Ghost.Updates

#print axioms Ghost.Updates.exactBootstrap
#print axioms Ghost.Updates.enrolledTrace
#print axioms Ghost.Updates.withdrawnAfterSave
