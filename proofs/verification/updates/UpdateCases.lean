import UpdateLog
import RecordRows

namespace Ghost.Updates

def table (s : State) (running : Nat) : List Bool :=
  [false,true].flatMap fun auto =>
    [1,2].flatMap fun root =>
      [1,2].flatMap fun value =>
        [5,6,7,8,9].map fun n => admits s running auto ⟨n,root,value⟩

def state (mirror approved : Nat) : State :=
  ⟨mirror,if approved = 0 then none else some ⟨approved,1,1⟩⟩

theorem initial : table (state 0 0) 0 = Samples.state0 := by decide
theorem previous : table (state 5 0) 5 = Samples.state1 := by decide
theorem enrolledState : table (state 7 7) 7 = Samples.state2 := by decide
theorem newReceipt : table (state 5 7) 5 = Samples.state3 := by decide
theorem highMirror : table (state 8 7) 7 = Samples.state4 := by decide
theorem lateReader : table (state 5 6) 8 = Samples.state5 := by decide

def first : Release := ⟨7,100,1,2,1,1⟩
def second : Release := ⟨8,200,1,3,2,2⟩

/-- Public labels. This table describes positive authentication
    decisions for two installers with distinct release signers. -/
def fixture : Evidence where
  parse := fun b => if b = 1 then some first else if b = 2 then some second else none
  offline := fun k script => k == 1 && (script == 1 || script == 2)
  releaseSigned := fun k script => k == script + 1
  archive := fun k asset => k == asset + 1
  pinnedAsset := fun script asset => script == asset
  digest := id

def issue (p : Release) (auto : Bool) (cut : Cut) : Decision :=
  ⟨some 1,200,auto,p,true,cut⟩

def migration := issue first false .active
def lost := issue second true .approved
def finishRetry := issue second true .active
def old := issue first true .active

theorem interruptedExample :
    finish fixture (state 5 0) [migration,lost] = ⟨7,some (receipt fixture second)⟩ ∧
    log fixture (state 5 0) [migration,lost,old,finishRetry] = [migration,finishRetry] := by
  decide

theorem rotate :
    first.signer ≠ second.signer ∧ first.root = second.root ∧
    ready fixture (some 1) 200 (state 7 7) true second true = true := by decide

theorem atExpiry :
    authentic fixture (some 1) 100 first = true ∧
    authentic fixture (some 1) 2592099 first = true ∧
    authentic fixture (some 1) 2592100 first = false := by decide

theorem needsBoth :
    authentic {fixture with offline := fun _ _ => false} (some 1) 100 first = false ∧
    authentic {fixture with releaseSigned := fun _ _ => false} (some 1) 100 first = false := by decide

theorem legacyBlocked :
    ready fixture (some 1) 200 (state 5 0) true first true = false ∧
    ready fixture (some 1) 200 (state 7 0) false first true = false := by decide

theorem advanceDespiteLoss :
    minimum (finish fixture (state 5 0) [migration,lost,old]) = 8 := by decide

def interruptedState : State := ⟨7,some (receipt fixture second)⟩

theorem signedContents {q : Release} (h : fixture.parse q.installer = some q) :
    q = first ∨ q = second := by
  simp only [fixture] at h
  split at h
  · exact Or.inl (Option.some.inj h).symm
  split at h
  · exact Or.inr (Option.some.inj h).symm
  contradiction

theorem olderBelow :
    ∀ q : Release, fixture.parse q.installer = some q → some 1 = some q.root →
      q.signer = 2 → fixture.offline q.root q.installer = true →
      q.build < minimum interruptedState ∨ q.issued + 2592000 ≤ 200 := by
  intro q parsed _ former _
  rcases signedContents parsed with rfl|rfl
  · exact Or.inl (by decide)
  · exact False.elim ((by decide : second.signer ≠ 2) former)

theorem authorizedRotation :
    authentic fixture (some 1) 200 first = true ∧
    ready fixture (some 1) 200 interruptedState true second true = true ∧
    second.signer ≠ 2 := by
  have retry : ready fixture (some 1) 200 interruptedState true second true = true := by decide
  exact ⟨by decide,retry,notOlderApproval retry olderBelow⟩

theorem cannotRelabel :
    authentic fixture (some 1) 200 {second with signer := 2} = false ∧
    authentic fixture (some 1) 200 {first with build := 8} = false := by decide

end Ghost.Updates

#print axioms Ghost.Updates.initial
#print axioms Ghost.Updates.previous
#print axioms Ghost.Updates.enrolledState
#print axioms Ghost.Updates.newReceipt
#print axioms Ghost.Updates.highMirror
#print axioms Ghost.Updates.lateReader
#print axioms Ghost.Updates.interruptedExample
#print axioms Ghost.Updates.rotate
#print axioms Ghost.Updates.atExpiry
#print axioms Ghost.Updates.needsBoth
#print axioms Ghost.Updates.legacyBlocked
#print axioms Ghost.Updates.advanceDespiteLoss
#print axioms Ghost.Updates.signedContents
#print axioms Ghost.Updates.olderBelow
#print axioms Ghost.Updates.authorizedRotation
#print axioms Ghost.Updates.cannotRelabel
