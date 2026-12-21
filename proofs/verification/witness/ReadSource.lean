import PublicWindow

namespace Ghost.Witness

-- Identifiers stand for exact hashes and origins. A checked read has
-- parsed the expected shape, recomputed the hash and checked the height.
abbrev Id := Nat

structure Head where
  height : Nat
  hash : Id
  parent : Id
  checked : Bool
  deriving DecidableEq

structure Source where
  origin : Id
  network : Option Nat
  first : Option Head
  retry : Option Head
  middle : Option Head
  deriving DecidableEq

def readHead (value : Option Head) := value.filter Head.checked

-- The application waits once when a source is one block behind.
def current (s : Source) (top : Nat) : Option Head :=
  if s.network = some chainId then
    (readHead s.first).bind fun h =>
      if h.height+1 = top then readHead s.retry else some h
  else none

def follow (top : Nat) (h : Head) (middle : Option Head) : Option Id :=
  if h.height < top ∨ h.height > top+lead then none
  else if h.height = top then some h.hash
  else if h.height = top+1 then some h.parent
  else (readHead middle).bind fun m =>
    if m.height+1 = h.height ∧ h.parent = m.hash then some m.parent else none

def observed (s : Source) (top : Nat) : Option Id :=
  (current s top).bind fun h => follow top h s.middle

def Linked (top : Nat) (id : Id) (h : Head) (middle : Option Head) :=
  (h.height = top ∧ h.hash = id) ∨
  (h.height = top+1 ∧ h.parent = id) ∨
  (h.height = top+2 ∧ ∃ m, middle = some m ∧ m.checked = true ∧
    m.height = top+1 ∧ h.parent = m.hash ∧ m.parent = id)

variable {top : Nat} {s : Source} {h : Head} {id : Id}

theorem readExact {o : Option Head} : readHead o = some h ↔ o = some h ∧ h.checked = true := by
  simp [readHead]

theorem latest (s : Source) (top : Nat) (h : Head) :
    current s top = some h ↔
      s.network = some chainId ∧ ∃ a, s.first = some a ∧ a.checked = true ∧
        (if a.height+1 = top then s.retry = some h ∧ h.checked = true else a = h) := by
  simp only [current]
  split
  · rename_i net
    simp only [net,true_and,Option.bind_eq_some_iff,readExact]
    apply exists_congr
    intro a
    split <;> simp [readExact,and_assoc]
  · rename_i wrong
    simp [wrong]

theorem seen (hit : current s top = some h) :
    s.network = some chainId ∧ h.checked = true := by
  obtain ⟨net,a,_,ok,which⟩ := (latest s top h).mp hit
  refine ⟨net,?_⟩
  split at which
  · exact which.2
  · rw [← which,ok]

end Ghost.Witness

#print axioms Ghost.Witness.readExact
#print axioms Ghost.Witness.latest
#print axioms Ghost.Witness.seen
