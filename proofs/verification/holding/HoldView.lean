import ActiveRequest

namespace Ghost.HoldCheck

structure View (D : Type) where
  network : Nat
  tip : Nat
  dataAt : Nat → Option D
  markersAt : Nat → Option D

structure Question (D : Type) where
  network : Nat
  height : Nat
  root : D
  markers : D
  deriving DecidableEq

def depth := 2
variable {D : Type}

def select (v : View D) (h : Nat) : Option (Question D) := do
  if h + depth > v.tip then return ← none
  let root ← v.dataAt h
  let spent ← v.markersAt v.tip
  return ⟨v.network,h,root,spent⟩

variable {v w : View D} {q : Question D} {h : Nat}

theorem exactRoots : select v h = some q ↔
    v.network = q.network ∧ h = q.height ∧ h + depth ≤ v.tip ∧
    v.dataAt h = some q.root ∧ v.markersAt v.tip = some q.markers := by
  by_cases bad : h + depth > v.tip
  · simp [select,bad,Nat.not_le_of_gt bad]
  have enough := Nat.le_of_not_lt bad
  cases q
  cases a : v.dataAt h <;> cases b : v.markersAt v.tip <;>
    simp [select,bad,enough,a,b,Option.bind]

theorem twoNewer (ok : select v h = some q) :
    h ≤ v.tip ∧ 2 ≤ v.tip - h ∧ v.dataAt h ≠ none ∧ v.markersAt v.tip ≠ none := by
  obtain ⟨_,_,d,a,b⟩ := exactRoots.mp ok
  unfold depth at d
  exact ⟨by omega,by omega,by simp [a],by simp [b]⟩

theorem checkedSub (tip h : Nat) :
    h + depth ≤ tip ↔ h ≤ tip ∧ depth ≤ tip - h := by omega

variable [DecidableEq D]

def matchesView (v : View D) (q : Question D) := decide (select v q.height = some q)

theorem currentIff : matchesView v q = true ↔
    v.network = q.network ∧ q.height + depth ≤ v.tip ∧
    v.dataAt q.height = some q.root ∧ v.markersAt v.tip = some q.markers := by
  simp only [matchesView,decide_eq_true_eq,exactRoots,true_and]

theorem reuse (issued : select v h = some q) : matchesView w q = true ↔
    w.network = v.network ∧ h + depth ≤ w.tip ∧
    w.dataAt h = v.dataAt h ∧ w.markersAt w.tip = v.markersAt v.tip := by
  obtain ⟨net,rfl,_,a,b⟩ := exactRoots.mp issued
  rw [currentIff,a,b,net]

def answer (v : View D) (q : Question D) (valid : Bool) :=
  verify (matchesView v q) valid

variable {valid : Bool} {a b : Nat} {x : Slot}

theorem acceptedIff :
    (answer v q valid a b x).1 = .accepted ↔
    v.network = q.network ∧ q.height + depth ≤ v.tip ∧
    v.dataAt q.height = some q.root ∧ v.markersAt v.tip = some q.markers ∧
    valid = true ∧ ∃ d, x = some ⟨d,false⟩ ∧ a < d ∧ b < d := by
  simp only [answer,verifyIff,currentIff,and_assoc]

theorem changedState (issued : select v h = some q)
    (different : w.network ≠ v.network ∨ w.tip < h + depth ∨
      w.dataAt h ≠ v.dataAt h ∨ w.markersAt w.tip ≠ v.markersAt v.tip) :
    answer w q valid a b x = (.stale,x) := by
  have no : matchesView w q ≠ true := by
    intro ok
    obtain ⟨net,enough,root,markers⟩ := (reuse issued).mp ok
    rcases different with d|d|d|d
    · exact d net
    · omega
    · exact d root
    · exact d markers
  simp [answer,verify,Bool.eq_false_iff.mpr no]

end Ghost.HoldCheck

#print axioms Ghost.HoldCheck.exactRoots
#print axioms Ghost.HoldCheck.twoNewer
#print axioms Ghost.HoldCheck.checkedSub
#print axioms Ghost.HoldCheck.currentIff
#print axioms Ghost.HoldCheck.reuse
#print axioms Ghost.HoldCheck.acceptedIff
#print axioms Ghost.HoldCheck.changedState
