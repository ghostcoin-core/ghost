import RecoveredNote

namespace Ghost.Recovery

structure Tip where
  network : Nat
  blockHash : Nat
  deriving DecidableEq

inductive Status where
  | unspent
  | spent (position : Nat)
  deriving DecidableEq

structure Stored where
  tip : Tip
  status : Status
  purpose : Option Nat
  deriving DecidableEq

abbrev Spends := List (Nat × Nat)

def purpose (s : Status) (ps : Option (List Nat)) : Option Nat :=
  match s,ps with
  | .spent i,some xs => xs[i-1]?
  | _,_ => none

def report (v : Tip) (s : Status) (ps : Option (List Nat)) : Stored := ⟨v,s,purpose s ps⟩
def readAt (v : Tip) (r : Stored) :=
  if v = r.tip then some (r.status,r.purpose) else none

def located (xs : Spends) (marker : Nat) : Status → Prop
  | .unspent => marker ∉ xs.map Prod.fst
  | .spent p => ∃ i code, p = i+1 ∧ xs[i]? = some (marker,code)

variable {v w : Tip} {s : Status} {m i p : Nat} {xs : Spends}

theorem freshRead {r : Stored} {item} :
    readAt v r = some item ↔ v = r.tip ∧ (r.status,r.purpose) = item := by
  by_cases same : v = r.tip <;> simp [readAt,same]

theorem wrongHistory {r : Stored} (bad : v.network ≠ r.tip.network ∨ v.blockHash ≠ r.tip.blockHash) :
    readAt v r = none := by
  have diff : v ≠ r.tip := by intro eq; rw [eq] at bad; simp at bad
  simp [readAt,diff]

theorem found (pos : located xs m (.spent i)) :
    0 < i ∧ i ≤ xs.length ∧ ∃ code, (m,code) ∈ xs ∧ purpose (.spent i) (some (xs.map Prod.snd)) = some code := by
  obtain ⟨j,code,rfl,h⟩ := pos
  have len := (List.getElem?_eq_some_iff.mp h).choose
  refine ⟨by omega,by omega,code,List.mem_of_getElem? h,?_⟩
  simp [purpose,List.getElem?_map,h]

theorem fromReceipt (pos : located xs m s) (ps : Option (List Nat))
    (source : ps = none ∨ ps = some (xs.map Prod.snd))
    (result : readAt w (report v s ps) = some (s,some p)) :
    w = v ∧ (m,p) ∈ xs ∧ ∃ j, s = .spent (j+1) ∧ xs[j]? = some (m,p) := by
  obtain ⟨same,out⟩ := freshRead.mp result
  refine ⟨same,?_⟩
  cases s with
  | unspent => simp [report,purpose] at out
  | spent i =>
    rcases source with rfl|rfl
    · simp [report,purpose] at out
    obtain ⟨j,code,rfl,entry⟩ := pos
    simp [report,purpose,List.getElem?_map,entry] at out
    subst code
    exact ⟨List.mem_of_getElem? entry,j,rfl,entry⟩

theorem retainedAt {n code : Nat} (prior : xs[n]? = some (m,code)) (suffix : Spends) :
    located (xs ++ suffix) m (.spent (n+1)) ∧
    purpose (.spent (n+1)) (some ((xs ++ suffix).map Prod.snd)) = some code := by
  have atIndex : (xs ++ suffix)[n]? = some (m,code) := by
    rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp prior).choose),prior]
  exact ⟨⟨n,code,rfl,atIndex⟩,by rw [purpose,Nat.add_sub_cancel,List.getElem?_map,atIndex]; rfl⟩

theorem noPurposeWithoutReceipts (v : Tip) (i : Nat) :
    readAt v (report v (.spent (i+1)) none) = some (.spent (i+1),none) ∧
    readAt v (report v .unspent none) = some (.unspent,none) := by
  simp [readAt,report,purpose]

end Ghost.Recovery

#print axioms Ghost.Recovery.freshRead
#print axioms Ghost.Recovery.wrongHistory
#print axioms Ghost.Recovery.found
#print axioms Ghost.Recovery.fromReceipt
#print axioms Ghost.Recovery.retainedAt
#print axioms Ghost.Recovery.noPurposeWithoutReceipts
