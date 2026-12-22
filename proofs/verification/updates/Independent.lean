import Hybrid

namespace Ghost.Updates

/-- Components come from the canonical tag parser. Each is in 0..999. -/
structure Version where
  major : Fin 1000
  minor : Fin 1000
  patch : Fin 1000
  deriving DecidableEq

def Version.code (v : Version) : Nat :=
  v.major.val * 1000000 + v.minor.val * 1000 + v.patch.val

theorem versionOrder (a b : Version) :
    a.code < b.code ↔ a.major < b.major ∨ (a.major = b.major ∧
      (a.minor < b.minor ∨ (a.minor = b.minor ∧ a.patch < b.patch))) := by
  unfold Version.code
  omega

/-- A verified recovery statement identifies the enrolled key pair and
    the nonce it actually covered. First and second come from verification
    under the classical and hash-based roles respectively. -/
structure Recovery where
  root : Nat
  nonce : Nat
  deriving DecidableEq

def witnessed (session first second : Recovery) (start finishTime : Nat) :=
  decide (first = session ∧ second = session ∧
    start ≤ finishTime ∧ finishTime < start + 1800)

theorem singleChallenge {f s a b : Recovery} {t u v w : Nat}
    (once : witnessed a f s t u = true) (again : witnessed b f s v w = true) :
    a = b ∧ t ≤ u ∧ u < t + 1800 ∧ v ≤ w ∧ w < v + 1800 := by
  simp only [witnessed, decide_eq_true_eq] at once again
  exact ⟨once.1.symm.trans again.1, once.2.2.1, once.2.2.2, again.2.2⟩

/-- A receipt can be retained after the witness returns. It does not
    authorize an installer. The two file identifiers represent complete
    byte strings, independently of any displayed hash. -/
structure Review where
  root : Nat
  receipt : Recovery
  first : Recovery
  second : Recovery
  previous : Version
  tag : Version
  rebuilt : Nat
  candidate : Nat
  confirmed : Version × Nat
  deriving DecidableEq

inductive OfflineStatement where
  | recover (response : Recovery)
  | install (review : Review)

/-- Only explicitly confirmed, reconstructed candidates give installer
    decisions. The receipt is checked for both roles under this pair.
    Confirmation binds the displayed tag and digest. -/
def permits (e : Evidence) (root file : Nat) : OfflineStatement → Bool
  | .recover _ => false
  | .install r => decide (r.root = root ∧ r.receipt.root = root ∧
      r.first = r.receipt ∧ r.second = r.receipt ∧ 0 < r.previous.code ∧
      r.previous.code < r.tag.code ∧ r.rebuilt = r.candidate ∧
      r.candidate = file ∧ r.confirmed = (r.tag, e.digest file)) &&
      match e.parse file with
      | some p => decide (p.root = root ∧ p.build = r.tag.code)
      | none => false

/-- A role is credited only with the verified statements it actually
    supplied. The two lists need not arrive in order or agree. -/
def reviewed (e : Evidence) (left right : List OfflineStatement) : Approvals :=
  ⟨fun k f => left.any (permits e k f), fun k f => right.any (permits e k f)⟩

def fromReview (e : Evidence) (entries : List OfflineStatement) (root : Nat) (p : Release) : Prop :=
  ∃ r : Review, OfflineStatement.install r ∈ entries ∧
    r.root = root ∧ r.receipt.root = root ∧ r.first = r.receipt ∧ r.second = r.receipt ∧
    r.rebuilt = p.installer ∧ r.candidate = p.installer ∧ r.confirmed = (r.tag, e.digest p.installer) ∧
    r.previous.code < p.build ∧ r.tag.code = p.build

/-- For every actual activation in an enrolled trace, even after
    interrupted saves, the same running file was independently rebuilt
    by both roles, under the saved pair and above both reported floors.
    The signer histories can contain arbitrarily many recovery responses. -/
theorem independentRebuild {e : Evidence} {s : State} {r : Record}
    {xs : List Decision} {a : Decision} {left right : List OfflineStatement}
    (initial : s.approval = some r)
    (run : a ∈ log (hybrid e (reviewed e left right)) s xs) :
    fromReview e left r.root a.program ∧ fromReview e right r.root a.program ∧
    minimum s ≤ a.program.build := by
  obtain ⟨_,floor,l,h,_⟩ := enrolledTrace initial run
  have parse : e.parse a.program.installer = some a.program :=
    decoded (e := hybrid e (reviewed e left right)) (authenticRun run).1
  have one (entries : List OfflineStatement)
      (ok : entries.any (permits e r.root a.program.installer) = true) :
      fromReview e entries r.root a.program := by
    obtain ⟨item,mem,accept⟩ := List.any_eq_true.mp ok
    cases item with
    | recover _ => contradiction
    | install x =>
      simp only [permits,parse,Bool.and_eq_true,decide_eq_true_eq] at accept
      obtain ⟨⟨root,pair,first,second,_,newer,built,bytes,digest⟩,_,version⟩ := accept
      exact ⟨x,mem,root,pair,first,second,built.trans bytes,bytes,digest,version.symm ▸ newer,
        version.symm⟩
  exact ⟨one left l,one right h,floor⟩

end Ghost.Updates

#print axioms Ghost.Updates.versionOrder
#print axioms Ghost.Updates.singleChallenge
#print axioms Ghost.Updates.independentRebuild
