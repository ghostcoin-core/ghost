import PublicAgreement
import WorkExpiry
import CheckpointKeys
import AcceptedWork

namespace Ghost.Witness

-- The store and chosen path are the worker's local output. The caller
-- supplies a checked pin read and a report from the selected endpoint.
structure Report where
  pinHeight : Option Nat
  pinHash : Id
  top : Nat
  tip : Id
  deriving DecidableEq

structure Pair where
  left : Source
  right : Source
  deriving DecidableEq

def matchView (s : Best.Store) (a : Best.Path) (r : Report) :=
  decide (r.pinHeight = some s.start ∧ 0 < s.start ∧ r.pinHash = s.pin ∧
    s.start ≤ r.top ∧ r.top - s.start ≤ window ∧
    Best.height s a = r.top ∧ a.getLast? = some r.tip)

def timeAt (s : Best.Store) (r : Report) (times : Id → Nat) (difficulty now : Nat) : Window :=
  ⟨times s.pin,times r.tip,now,difficulty,s.work s.pin,s.work r.tip⟩

def screen (s : Best.Store) (a : Best.Path) (r : Report) (pair : Pair)
    (times : Id → Nat) (difficulty now : Nat) :=
  matchView s a r && agrees pair.left pair.right r.top r.tip &&
    checkTipWork (timeAt s r times difficulty now)

variable {s : Best.Store} {a b : Best.Path} {r : Report} {pair : Pair}
  {times : Id → Nat} {d now : Nat}

theorem screenExact : screen s a r pair times d now = true ↔
    matchView s a r = true ∧
    pair.left.origin ≠ pair.right.origin ∧
    Attested pair.left r.top r.tip ∧ Attested pair.right r.top r.tip ∧
    Timely (timeAt s r times d now) ∧
    s.work s.pin + minimum (timeAt s r times d now) ≤ s.work r.tip := by
  simp only [screen,Bool.and_eq_true,both,accept,and_assoc]
  rfl

theorem noStart (missing : r.pinHeight = none) : screen s a r pair times d now = false := by
  simp [screen,matchView,missing]

theorem localTip (ok : screen s a r pair times d now = true) :
    r.pinHeight = some s.start ∧ 0 < s.start ∧ r.pinHash = s.pin ∧
    r.top ≤ s.start + 1024 ∧ Best.height s a = r.top ∧
    a.getLast? = some r.tip ∧ s.work s.pin < s.work r.tip := by
  unfold screen at ok
  obtain ⟨pre,work⟩ := Bool.and_eq_true_iff.mp ok
  have facts := (Bool.and_eq_true_iff.mp pre).1
  simp only [matchView,decide_eq_true_eq,window] at facts
  exact ⟨facts.1,facts.2.1,facts.2.2.1,by omega,facts.2.2.2.2.2.1,
    facts.2.2.2.2.2.2,positiveWork work⟩

theorem suffixLimit (link : Best.Linked s a) (ok : screen s a r pair times d now = true) :
    2 ≤ a.length ∧ a.length ≤ 1025 := by
  obtain ⟨_,_,_,near,top,endAt,inc⟩ := localTip ok
  have count := Best.anchored link
  rw [Best.height] at top
  rw [List.getLast?_eq_getElem?] at endAt
  by_cases single : a.length = 1
  · rw [single] at endAt
    have same := Option.some.inj (link.base.symm.trans endAt)
    rw [same] at inc
    omega
  · omega

theorem exactPinKeys (active : Best.Linked s a) (branch : Best.Linked s b)
    {i x h : Nat} (previous : b[i]? = some x) (next : h = s.number x+1)
    (known : Nat → Option Id) (ready : ∀ k ∈ keys s.start, (known k).isSome) :
    (Best.seed h < s.start ∧ Best.seed h ∈ keys s.start ∧
      (Best.branchKey s a known h x).isSome) ∨
    (s.start ≤ Best.seed h ∧ Best.branchKey s a known h x = Best.lookup s b (Best.seed h)) := by
  have loc := branch.number previous
  by_cases old : Best.seed h < s.start
  · have mem : Best.seed h ∈ keys s.start :=
      allKeys (height := h) (by omega) old
    exact Or.inl ⟨old,mem,by rw [Best.olderPin _ _ _ _ _ old]; exact ready _ mem⟩
  · exact Or.inr ⟨by omega,Best.ownAncestor active branch previous next (by omega) known⟩

end Ghost.Witness

#print axioms Ghost.Witness.screenExact
#print axioms Ghost.Witness.noStart
#print axioms Ghost.Witness.localTip
#print axioms Ghost.Witness.suffixLimit
#print axioms Ghost.Witness.exactPinKeys
