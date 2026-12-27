import Installer

namespace Ghost.Updates

/-- Verification results are supplied by trusted local checks.
    The policy makes no claim about any signature or digest algorithm. -/
structure Release where
  build : Nat
  issued : Nat
  root : Nat
  signer : Nat
  installer : Nat
  asset : Nat
  deriving DecidableEq, Repr

/-- Parsing is deterministic for the selected operating system and
    architecture. It reads the metadata from this complete installer. -/
structure Evidence where
  parse : Nat → Option Release
  offline : Nat → Nat → Bool
  releaseSigned : Nat → Nat → Bool
  archive : Nat → Nat → Bool
  pinnedAsset : Nat → Nat → Bool
  digest : Nat → Nat

def lifetime : Nat := 30*24*60*60

def receipt (e : Evidence) (p : Release) : Record :=
  ⟨p.build,p.root,e.digest p.installer⟩

def authentic (e : Evidence) (pin : Option Nat) (now : Nat) (p : Release) : Bool :=
  decide (e.parse p.installer = some p ∧ pin = some p.root) &&
  decide (p.root ≠ p.signer) &&
  decide (0 < p.build ∧ p.build < 10^9 ∧ 0 < p.issued ∧ p.issued < 10^10) &&
  decide (p.issued ≤ now ∧ now < p.issued + lifetime) &&
  e.offline p.root p.installer && e.releaseSigned p.signer p.installer

/-- A numbered activation must pass the final check while serialized.
    The receipt uses the full installer, not just its inner program. -/
def ready (e : Evidence) (pin : Option Nat) (now : Nat) (s : State) (scheduled : Bool)
    (p : Release) (bodyMatches : Bool) :=
  authentic e pin now p && bodyMatches && admits s p.build scheduled (receipt e p) &&
    e.archive p.signer p.asset && e.pinnedAsset p.installer p.asset

variable {e : Evidence} {pin : Option Nat} {now : Nat} {s : State} {auto body : Bool}
    {p : Release}

theorem decoded (h : authentic e pin now p = true) : e.parse p.installer = some p := by
  simp only [authentic,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1

theorem fixedMetadata {q : Release} {key whenChecked}
    (h : authentic e pin now p = true) (also : authentic e key whenChecked q = true)
    (same : p.installer = q.installer) : p = q := by
  have eq := decoded h
  rw [same] at eq
  exact Option.some.inj (eq.symm.trans (decoded also))

theorem both (h : authentic e pin now p = true) :
    pin = some p.root ∧ p.root ≠ p.signer ∧ e.offline p.root p.installer = true ∧
    e.releaseSigned p.signer p.installer = true := by
  simp only [authentic,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.2,h.1.1.1.1.2,h.1.2,h.2⟩

theorem numbered (h : authentic e pin now p = true) :
    0 < p.build ∧ p.build ≤ 999999999 ∧ 0 < p.issued ∧ p.issued ≤ 9999999999 := by
  simp only [authentic,Bool.and_eq_true,decide_eq_true_eq] at h
  omega

theorem fresh (h : authentic e pin now p = true) :
    p.issued ≤ now ∧ now < p.issued + 2592000 := by
  simp only [authentic,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.2

theorem unconfigured (e : Evidence) (now : Nat) (p : Release) :
    authentic e none now p = false := by simp [authentic]

theorem expired (e : Evidence) (pin : Option Nat) (p : Release) (now : Nat)
    (old : p.issued + 2592000 ≤ now) : authentic e pin now p = false := by
  cases ok : authentic e pin now p with
  | false => rfl
  | true => have := fresh ok; omega

theorem notYet (e : Evidence) (pin : Option Nat) (p : Release) (now : Nat)
    (early : now < p.issued) : authentic e pin now p = false := by
  cases ok : authentic e pin now p with
  | false => rfl
  | true => have := fresh ok; omega

theorem authorized (h : ready e pin now s auto p body = true) :
    authentic e pin now p = true ∧ body = true ∧
    admits s p.build auto (receipt e p) = true ∧
    e.archive p.signer p.asset = true ∧ e.pinnedAsset p.installer p.asset = true := by
  simpa only [ready,Bool.and_eq_true,and_assoc] using h

theorem boundPair (h : ready e pin now s auto p body = true) :
    e.offline p.root p.installer = true ∧ e.releaseSigned p.signer p.installer = true ∧
    e.archive p.signer p.asset = true ∧ e.pinnedAsset p.installer p.asset = true := by
  have ok := authorized h
  have sig := (both ok.1).2.2
  exact ⟨sig.1,sig.2,ok.2.2.2⟩

theorem localAuthority {a : Record} (h : ready e pin now s auto p body = true)
    (known : s.approval = some a) : pin = some a.root ∧ p.root = a.root := by
  have eq : a.root = p.root := sameAuthority (authorized h).2.2.1 known
  exact ⟨(both (authorized h).1).1.trans (congrArg some eq.symm),eq.symm⟩

theorem sameBytes {a : Release} (h : ready e pin now s auto p body = true)
    (prior : s.approval = some (receipt e a)) (equal : p.build = a.build)
    (binds : e.digest a.installer = e.digest p.installer → a.installer = p.installer) :
    a.installer = p.installer := by
  have eq := sameApproval (authorized h).2.2.1 prior equal
  exact binds (congrArg Record.digest eq)

/-- A change of signer is effective against earlier approved installers
    when their builds are below the recorded floor or their approval
    window has ended. A new key alone is no global revocation oracle. -/
theorem notOlderApproval {old : Nat} (h : ready e pin now s auto p body = true)
    (withdrawn : ∀ q : Release, e.parse q.installer = some q → pin = some q.root → q.signer = old →
      e.offline q.root q.installer = true →
      q.build < minimum s ∨ q.issued + 2592000 ≤ now) : p.signer ≠ old := by
  intro eq
  have ok := (authorized h).1
  have signed := both ok
  have lower : minimum s ≤ p.build := (noDowngrade (authorized h).2.2.1).2.1
  have time := fresh ok
  have := withdrawn p (decoded ok) signed.1 eq signed.2.2.1
  omega

end Ghost.Updates

#print axioms Ghost.Updates.decoded
#print axioms Ghost.Updates.fixedMetadata
#print axioms Ghost.Updates.both
#print axioms Ghost.Updates.numbered
#print axioms Ghost.Updates.fresh
#print axioms Ghost.Updates.unconfigured
#print axioms Ghost.Updates.expired
#print axioms Ghost.Updates.notYet
#print axioms Ghost.Updates.authorized
#print axioms Ghost.Updates.boundPair
#print axioms Ghost.Updates.localAuthority
#print axioms Ghost.Updates.sameBytes
#print axioms Ghost.Updates.notOlderApproval
