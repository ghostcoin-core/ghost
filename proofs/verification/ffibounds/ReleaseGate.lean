import FfiLayout
import StatusSafety

namespace Ghost.FfiBounds

/-- Compile-time Go build flags governing verifier linkage, tree depth, and
    production root-key embedding across `core/ghostpriv/` and `core/ghosttree/`. -/
structure BuildFlags where
  cgo : Bool
  ghostrelease : Bool
  ghostproofs : Bool
  ghosttreetest14 : Bool
  supportedOS : Bool
deriving DecidableEq

/-- `core/ghostpriv/verifier_release_guard.go`:
    `//go:build ghostrelease && !cgo && (linux || darwin)` fails compilation. -/
def refusedReleaseWithoutCgo (f : BuildFlags) : Bool :=
  f.ghostrelease && !f.cgo && f.supportedOS

/-- `core/ghosttree/depth_refuse.go`:
    `//go:build ghostrelease && ghosttreetest14` fails compilation. -/
def refusedReleaseWithTest14 (f : BuildFlags) : Bool :=
  f.ghostrelease && f.ghosttreetest14

/-- A build configuration compiles only if neither compile-time refusal triggers. -/
def compiles (f : BuildFlags) : Bool :=
  !refusedReleaseWithoutCgo f && !refusedReleaseWithTest14 f

/-- `core/ghosttree/depth_14.go` vs `depth_32.go`. -/
def treeDepth (f : BuildFlags) : Nat :=
  if f.ghosttreetest14 then test14TreeDepth else releaseTreeDepth

/-- `core/ghostpriv/verifier_cgo.go` (`//go:build cgo && (ghostrelease || ghostproofs) && (linux || darwin)`)
    versus `core/ghostpriv/verifier_nocgo.go` (`!(...)`). -/
def hasCgoVerifier (f : BuildFlags) : Bool :=
  f.cgo && (f.ghostrelease || f.ghostproofs) && f.supportedOS

/-- `core/ghostpriv/verifier_cgo_productionroot.go`:
    `//go:build cgo && ghostrelease && (linux || darwin)`. -/
def hasProductionRoots (f : BuildFlags) : Bool :=
  f.cgo && f.ghostrelease && f.supportedOS

/-- Root verifier kind (`RootKeyBundle = 1` or `RootKeyPublic = 2`). -/
inductive RootKind where
  | bundle
  | publicRoot
deriving DecidableEq

def expectedPathWord : RootKind → Nat
  | .bundle => rootKeyBundle
  | .publicRoot => rootKeyPublic

def expectedDigest : RootKind → List Nat
  | .bundle => bundleKeyDigest
  | .publicRoot => publicKeyDigest

/-- Exact Rust logic of `ghost_root_key_is_production` in `proofs/src/ffi.rs`:
    unknown path, null pointer, or wrong length -> `BAD_ARGUMENT` (3);
    caught panic -> `PANICKED` (4);
    pinned SHA-256 match -> `ACCEPTED` (0), otherwise `REJECTED` (1). -/
def rustRootKeyIsProduction (path : Nat) (nonNull : Bool) (keyLen : Nat)
    (rustSha256 : List Nat) (panicked : Bool) : Int :=
  if panicked then
    (statusPanicked : Int)
  else if path != rootKeyBundle && path != rootKeyPublic then
    (statusBadArgument : Int)
  else if !nonNull || keyLen != rootKeyBytes then
    (statusBadArgument : Int)
  else
    let want := if path == rootKeyBundle then bundleKeyDigest else publicKeyDigest
    if rustSha256 == want then (statusAccepted : Int) else (statusRejected : Int)

/-- Inputs observed by `loadProductionRootKey` in
    `core/ghostpriv/verifier_cgo_productionroot.go`. -/
structure KeyCandidate where
  hexValid : Bool
  keyLen : Nat
  pathWord : Nat
  goSha256 : List Nat
  embeddedDigest : List Nat
  rustNonNull : Bool
  rustSha256 : List Nat
  rustPanicked : Bool
deriving DecidableEq

/-- `checkRootKey` in `core/ghostpriv/verifier_cgo_root.go`:
    exact 124 bytes and little-endian path word match. -/
def checkRootKeyOk (kind : RootKind) (c : KeyCandidate) : Bool :=
  c.hexValid && decide (c.keyLen = rootKeyBytes) && decide (c.pathWord = expectedPathWord kind)

/-- `loadProductionRootKey` in `core/ghostpriv/verifier_cgo_productionroot.go`:
    returns non-nil key iff hex decodes, `checkRootKey` passes, Go's SHA-256
    matches the embedded digest, and C `ghost_root_key_is_production` returns
    `GHOST_PROOFS_ACCEPTED`. -/
def loadProductionRootKeyOk (kind : RootKind) (c : KeyCandidate) : Bool :=
  checkRootKeyOk kind c &&
  decide (c.goSha256 = c.embeddedDigest) &&
  decide (rustRootKeyIsProduction (expectedPathWord kind) c.rustNonNull c.keyLen c.rustSha256 c.rustPanicked =
    (statusAccepted : Int))

/-- Default verifier capabilities (`CanVerifyProofs`, `CanVerifyRootProofs`,
    and `eth.checkProofVerifier` public-network startup gate). -/
def defaultCanVerifyProofs (f : BuildFlags) : Bool :=
  hasCgoVerifier f

def defaultCanVerifyBundle (f : BuildFlags) (bundleLoaded : Bool) : Bool :=
  hasProductionRoots f && bundleLoaded

def defaultCanVerifyPublic (f : BuildFlags) (publicLoaded : Bool) : Bool :=
  hasProductionRoots f && publicLoaded

def defaultCanVerifyRoots (f : BuildFlags) (bundleLoaded publicLoaded : Bool) : Bool :=
  defaultCanVerifyBundle f bundleLoaded && defaultCanVerifyPublic f publicLoaded

def publicNetworkStartupOk (f : BuildFlags) (bundleLoaded publicLoaded : Bool) : Bool :=
  compiles f && defaultCanVerifyProofs f && defaultCanVerifyRoots f bundleLoaded publicLoaded

/-- Result of calling a root verifier (`VerifyBundleRoot` / `VerifyPublicRoot`). -/
inductive RootVerifyResult where
  | accepted
  | errBundleUnsupported
  | errPublicRootUnsupported
  | errProofRejected
deriving DecidableEq

/-- Unlinked (`nocgo`) default verifier responses (`verifier_nocgo.go`,
    `verifier.go`, `bundle.go`, `publicroot.go`). -/
def nocgoVerifyReveal : GoVerifyResult := .errNoVerifier
def nocgoVerifyHold : GoVerifyResult := .errNoVerifier
def nocgoVerifyBundle : RootVerifyResult := .errBundleUnsupported
def nocgoVerifyPublicRoot : RootVerifyResult := .errPublicRootUnsupported

/-- Runtime root-verification gate on the default verifier. -/
def defaultVerifyRoot (kind : RootKind) (f : BuildFlags) (keyLoaded : Bool)
    (cStatus : Int) : RootVerifyResult :=
  if !(hasProductionRoots f && keyLoaded) then
    match kind with
    | .bundle => .errBundleUnsupported
    | .publicRoot => .errPublicRootUnsupported
  else if cStatus == (statusAccepted : Int) then
    .accepted
  else
    .errProofRejected

theorem releaseExcludesTest14 (f : BuildFlags) (hc : compiles f = true) :
    ¬(f.ghostrelease = true ∧ f.ghosttreetest14 = true) := by
  intro ⟨hr, ht⟩
  simp [compiles, refusedReleaseWithTest14, hr, ht] at hc

theorem releaseAlwaysDepth32 (f : BuildFlags) (hc : compiles f = true)
    (hr : f.ghostrelease = true) :
    treeDepth f = releaseTreeDepth := by
  have hnot := releaseExcludesTest14 f hc
  cases ht : f.ghosttreetest14
  · simp [treeDepth, ht]
  · exact False.elim (hnot ⟨hr, ht⟩)

theorem releaseOnSupportedOSNeedsCgo (f : BuildFlags) (hc : compiles f = true)
    (hr : f.ghostrelease = true) (hos : f.supportedOS = true) :
    f.cgo = true := by
  cases hcgo : f.cgo
  · simp [compiles, refusedReleaseWithoutCgo, hr, hos, hcgo] at hc
  · rfl

theorem nocgoFailsClosedEverywhere (f : BuildFlags) (b p : Bool)
    (hno : hasCgoVerifier f = false) :
    defaultCanVerifyProofs f = false ∧
    defaultCanVerifyBundle f b = false ∧
    defaultCanVerifyPublic f p = false ∧
    defaultCanVerifyRoots f b p = false ∧
    publicNetworkStartupOk f b p = false := by
  have hprod : hasProductionRoots f = false := by
    cases f with | mk cgo rel prf t14 os =>
      cases cgo <;> cases rel <;> cases prf <;> cases os <;>
        simp_all [hasCgoVerifier, hasProductionRoots]
  simp [defaultCanVerifyProofs, defaultCanVerifyBundle, defaultCanVerifyPublic,
    defaultCanVerifyRoots, publicNetworkStartupOk, hno, hprod]

theorem nocgoDefaultCallsRefuse (f : BuildFlags) (b p : Bool) (code : Int)
    (hno : hasCgoVerifier f = false) :
    nocgoVerifyReveal = .errNoVerifier ∧
    nocgoVerifyHold = .errNoVerifier ∧
    defaultVerifyRoot .bundle f b code = .errBundleUnsupported ∧
    defaultVerifyRoot .publicRoot f p code = .errPublicRootUnsupported := by
  have hprod : hasProductionRoots f = false := by
    cases f with | mk cgo rel prf t14 os =>
      cases cgo <;> cases rel <;> cases prf <;> cases os <;>
        simp_all [hasCgoVerifier, hasProductionRoots]
  simp [nocgoVerifyReveal, nocgoVerifyHold, defaultVerifyRoot, hprod]

theorem ghostproofsAloneRefusesDefaultRoots (f : BuildFlags) (b p : Bool) (code : Int)
    (hnoRel : f.ghostrelease = false) :
    defaultCanVerifyBundle f b = false ∧
    defaultCanVerifyPublic f p = false ∧
    defaultCanVerifyRoots f b p = false ∧
    publicNetworkStartupOk f b p = false ∧
    defaultVerifyRoot .bundle f b code = .errBundleUnsupported ∧
    defaultVerifyRoot .publicRoot f p code = .errPublicRootUnsupported := by
  have hprod : hasProductionRoots f = false := by
    simp [hasProductionRoots, hnoRel]
  simp [defaultCanVerifyBundle, defaultCanVerifyPublic, defaultCanVerifyRoots,
    publicNetworkStartupOk, defaultVerifyRoot, hprod]

theorem productionDigestsDistinct :
    bundleKeyDigest ≠ publicKeyDigest ∧
    bundleKeyDigest.length = 32 ∧
    publicKeyDigest.length = 32 ∧
    rootKeyBundle ≠ rootKeyPublic := by
  decide

theorem rustRootKeyIsProdIff (path : Nat) (nonNull : Bool) (keyLen : Nat)
    (sha : List Nat) (panicked : Bool) :
    rustRootKeyIsProduction path nonNull keyLen sha panicked = (statusAccepted : Int) ↔
      nonNull = true ∧ keyLen = rootKeyBytes ∧ panicked = false ∧
      ((path = rootKeyBundle ∧ sha = bundleKeyDigest) ∨
       (path = rootKeyPublic ∧ sha = publicKeyDigest)) := by
  unfold rustRootKeyIsProduction
  cases panicked
  case true =>
    simp [statusPanicked, statusAccepted]
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hpb : path = rootKeyBundle
    · subst hpb
      simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, true_and]
      cases nonNull
      · simp [statusBadArgument, statusAccepted]
      · by_cases hlen : keyLen = rootKeyBytes
        · subst hlen
          simp only [Bool.not_true, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
            ↓reduceIte, true_and]
          by_cases hsha : sha = bundleKeyDigest
          · simp [hsha]
          · simp [hsha, statusRejected, statusAccepted, show rootKeyBundle ≠ rootKeyPublic by decide]
        · simp [hlen, statusBadArgument, statusAccepted]
    · by_cases hpp : path = rootKeyPublic
      · subst hpp
        simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          beq_iff_eq, hpb, false_and, false_or, true_and]
        cases nonNull
        · simp [statusBadArgument, statusAccepted]
        · by_cases hlen : keyLen = rootKeyBytes
          · subst hlen
            simp only [Bool.not_true, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte, true_and]
            by_cases hsha : sha = publicKeyDigest
            · simp [hsha]
            · simp [hsha, statusRejected, statusAccepted]
          · simp [hlen, statusBadArgument, statusAccepted]
      · simp [hpb, hpp, statusBadArgument, statusAccepted]

theorem productionKeyLoadIff (kind : RootKind) (c : KeyCandidate) :
    loadProductionRootKeyOk kind c = true ↔
      c.hexValid = true ∧
      c.keyLen = rootKeyBytes ∧
      c.pathWord = expectedPathWord kind ∧
      c.goSha256 = c.embeddedDigest ∧
      c.rustNonNull = true ∧
      c.rustPanicked = false ∧
      c.rustSha256 = expectedDigest kind := by
  unfold loadProductionRootKeyOk checkRootKeyOk
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [rustRootKeyIsProdIff]
  cases kind with
  | bundle =>
    simp only [expectedPathWord, expectedDigest, show rootKeyBundle ≠ rootKeyPublic by decide,
      false_and, or_false, true_and]
    constructor
    · rintro ⟨⟨⟨⟨hhex, hlen⟩, hpath⟩, hgo⟩, ⟨hnn, _, hpan, hsha⟩⟩
      exact ⟨hhex, hlen, hpath, hgo, hnn, hpan, hsha⟩
    · rintro ⟨hhex, hlen, hpath, hgo, hnn, hpan, hsha⟩
      exact ⟨⟨⟨⟨hhex, hlen⟩, hpath⟩, hgo⟩, ⟨hnn, hlen, hpan, hsha⟩⟩
  | publicRoot =>
    simp only [expectedPathWord, expectedDigest, show rootKeyPublic ≠ rootKeyBundle by decide,
      false_and, false_or, true_and]
    constructor
    · rintro ⟨⟨⟨⟨hhex, hlen⟩, hpath⟩, hgo⟩, ⟨hnn, _, hpan, hsha⟩⟩
      exact ⟨hhex, hlen, hpath, hgo, hnn, hpan, hsha⟩
    · rintro ⟨hhex, hlen, hpath, hgo, hnn, hpan, hsha⟩
      exact ⟨⟨⟨⟨hhex, hlen⟩, hpath⟩, hgo⟩, ⟨hnn, hlen, hpan, hsha⟩⟩

theorem noCrossPathProductionKey (c : KeyCandidate) :
    ¬(loadProductionRootKeyOk .bundle c = true ∧ loadProductionRootKeyOk .publicRoot c = true) := by
  intro ⟨hb, hp⟩
  have hb' := (productionKeyLoadIff .bundle c).mp hb
  have hp' := (productionKeyLoadIff .publicRoot c).mp hp
  have hpath : rootKeyBundle = rootKeyPublic := hb'.2.2.1.symm.trans hp'.2.2.1
  exact productionDigestsDistinct.2.2.2 hpath

theorem wrongKeyLengthFailsClosed (kind : RootKind) (c : KeyCandidate)
    (hlen : c.keyLen ≠ rootKeyBytes) :
    loadProductionRootKeyOk kind c = false := by
  cases ht : loadProductionRootKeyOk kind c
  · rfl
  · exact False.elim (hlen ((productionKeyLoadIff kind c).mp ht).2.1)

theorem wrongDigestFailsClosed (kind : RootKind) (c : KeyCandidate)
    (hbad : c.goSha256 ≠ c.embeddedDigest ∨ c.rustSha256 ≠ expectedDigest kind) :
    loadProductionRootKeyOk kind c = false := by
  cases ht : loadProductionRootKeyOk kind c
  · rfl
  · have hok := (productionKeyLoadIff kind c).mp ht
    rcases hbad with h1 | h2
    · exact False.elim (h1 hok.2.2.2.1)
    · exact False.elim (h2 hok.2.2.2.2.2.2)

theorem rustRejectOrPanicFailsClosed (kind : RootKind) (c : KeyCandidate)
    (hfail : rustRootKeyIsProduction (expectedPathWord kind) c.rustNonNull c.keyLen
      c.rustSha256 c.rustPanicked ≠ (statusAccepted : Int)) :
    loadProductionRootKeyOk kind c = false := by
  simp [loadProductionRootKeyOk, hfail]

theorem publicNetworkRequiresFullReleaseGate (f : BuildFlags) (c1 c2 : KeyCandidate)
    (h : publicNetworkStartupOk f
      (loadProductionRootKeyOk .bundle c1)
      (loadProductionRootKeyOk .publicRoot c2) = true) :
    f.cgo = true ∧
    f.ghostrelease = true ∧
    f.ghosttreetest14 = false ∧
    f.supportedOS = true ∧
    treeDepth f = releaseTreeDepth ∧
    c1.keyLen = rootKeyBytes ∧
    c2.keyLen = rootKeyBytes ∧
    c1.rustSha256 = bundleKeyDigest ∧
    c2.rustSha256 = publicKeyDigest := by
  unfold publicNetworkStartupOk defaultCanVerifyProofs defaultCanVerifyRoots
    defaultCanVerifyBundle defaultCanVerifyPublic hasProductionRoots at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hcomp, _⟩, ⟨⟨⟨hcgo, hrel⟩, hos⟩, hb⟩, ⟨_, hp⟩⟩ := h
  have hnot14 := releaseExcludesTest14 f hcomp
  have ht14 : f.ghosttreetest14 = false := by
    cases ht : f.ghosttreetest14
    · rfl
    · exact False.elim (hnot14 ⟨hrel, ht⟩)
  have hdep := releaseAlwaysDepth32 f hcomp hrel
  have hb' := (productionKeyLoadIff .bundle c1).mp hb
  have hp' := (productionKeyLoadIff .publicRoot c2).mp hp
  exact ⟨hcgo, hrel, ht14, hos, hdep, hb'.2.1, hp'.2.1, hb'.2.2.2.2.2.2, hp'.2.2.2.2.2.2⟩

end Ghost.FfiBounds

#print axioms Ghost.FfiBounds.releaseExcludesTest14
#print axioms Ghost.FfiBounds.releaseAlwaysDepth32
#print axioms Ghost.FfiBounds.releaseOnSupportedOSNeedsCgo
#print axioms Ghost.FfiBounds.nocgoFailsClosedEverywhere
#print axioms Ghost.FfiBounds.nocgoDefaultCallsRefuse
#print axioms Ghost.FfiBounds.ghostproofsAloneRefusesDefaultRoots
#print axioms Ghost.FfiBounds.productionDigestsDistinct
#print axioms Ghost.FfiBounds.rustRootKeyIsProdIff
#print axioms Ghost.FfiBounds.productionKeyLoadIff
#print axioms Ghost.FfiBounds.noCrossPathProductionKey
#print axioms Ghost.FfiBounds.wrongKeyLengthFailsClosed
#print axioms Ghost.FfiBounds.wrongDigestFailsClosed
#print axioms Ghost.FfiBounds.rustRejectOrPanicFailsClosed
#print axioms Ghost.FfiBounds.publicNetworkRequiresFullReleaseGate
