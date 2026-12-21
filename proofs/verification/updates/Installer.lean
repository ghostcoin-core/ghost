namespace Ghost.Updates

/-- Public identifiers stand for the locally pinned authority, the
    installer signing key, and the digest of a complete installer.
    Parsing and authentication are separate premises below. -/
structure Record where
  build : Nat
  root : Nat
  digest : Nat
  deriving DecidableEq, Repr

structure State where
  mirror : Nat
  approval : Option Record
  deriving DecidableEq, Repr

def minimum (s : State) := max s.mirror ((s.approval.map Record.build).getD 0)

def enrolled (s : State) (scheduled : Bool) (root : Nat) :=
  match s.approval with
  | none => !scheduled
  | some a => decide (a.root = root)

def equalBuild (s : State) (r : Record) :=
  if r.build = minimum s then decide (s.approval = some r) else true

/-- The running build is the floor used at the corresponding check.
    On the locked path the installer checks its own release number.
    The preliminary updater can have a different local number. -/
def admits (s : State) (running : Nat) (scheduled : Bool) (r : Record) :=
  enrolled s scheduled r.root &&
  decide (max (minimum s) running ≤ r.build) && equalBuild s r

variable {s : State} {running : Nat} {scheduled : Bool} {r a : Record}

theorem floorMirror (s : State) : s.mirror ≤ minimum s := Nat.le_max_left _ _

theorem floorSigned (h : s.approval = some a) : a.build ≤ minimum s := by
  simp [minimum,h]
  exact Nat.le_max_right _ _

theorem conditions : admits s running scheduled r = true ↔
    enrolled s scheduled r.root = true ∧ minimum s ≤ r.build ∧
    running ≤ r.build ∧ (r.build = minimum s → s.approval = some r) := by
  simp only [admits,Bool.and_eq_true,decide_eq_true_eq,equalBuild]
  by_cases e : r.build = minimum s
  · simp [e,Nat.max_le,and_assoc]
  · simp [e,Nat.max_le]

theorem noDowngrade (h : admits s running scheduled r = true) :
    s.mirror ≤ r.build ∧ minimum s ≤ r.build ∧ running ≤ r.build := by
  obtain ⟨_,b,c,_⟩ := conditions.mp h
  exact ⟨Nat.le_trans (floorMirror s) b,b,c⟩

theorem automatic (h : admits s running true r = true) :
    ∃ a, s.approval = some a ∧ a.root = r.root := by
  have e := (conditions.mp h).1
  cases val : s.approval with
  | none => simp [enrolled,val] at e
  | some a => exact ⟨a,rfl,by simpa [enrolled,val] using e⟩

theorem sameAuthority (h : admits s running scheduled r = true)
    (pinned : s.approval = some a) : a.root = r.root := by
  simpa [enrolled,pinned] using (conditions.mp h).1

theorem sameApproval (h : admits s running scheduled r = true)
    (pinned : s.approval = some a) (same : r.build = a.build) : a = r := by
  have lo := floorSigned pinned
  have hi := (noDowngrade h).2.1
  have v := (conditions.mp h).2.2.2 (by omega)
  exact Option.some.inj (pinned.symm.trans v)

theorem legacy (h : admits s running scheduled r = true) (old : s.approval = none) :
    scheduled = false ∧ s.mirror < r.build := by
  obtain ⟨auth,lo,_,retry⟩ := conditions.mp h
  have lt : minimum s < r.build := by
    apply Nat.lt_of_le_of_ne lo
    intro eq
    have present := retry eq.symm
    rw [old] at present
    contradiction
  exact ⟨by simpa [enrolled,old] using auth,Nat.lt_of_le_of_lt (floorMirror s) lt⟩

theorem newerMirror (h : admits s running scheduled r = true)
    (pinned : s.approval = some a) (behind : a.build < s.mirror) :
    s.mirror < r.build := by
  have lo := noDowngrade h
  apply Nat.lt_of_le_of_ne lo.1
  intro eq
  have same := (conditions.mp h).2.2.2 (by have := floorMirror s; omega)
  have : a = r := Option.some.inj (pinned.symm.trans same)
  subst r
  omega

theorem staleCheck (s : State) (running : Nat) (scheduled : Bool) (r : Record)
    (stale : r.build < minimum s) : admits s running scheduled r = false := by
  cases result : admits s running scheduled r with
  | false => rfl
  | true => have := noDowngrade result; omega

end Ghost.Updates

#print axioms Ghost.Updates.floorMirror
#print axioms Ghost.Updates.floorSigned
#print axioms Ghost.Updates.conditions
#print axioms Ghost.Updates.noDowngrade
#print axioms Ghost.Updates.automatic
#print axioms Ghost.Updates.sameAuthority
#print axioms Ghost.Updates.sameApproval
#print axioms Ghost.Updates.legacy
#print axioms Ghost.Updates.newerMirror
#print axioms Ghost.Updates.staleCheck
