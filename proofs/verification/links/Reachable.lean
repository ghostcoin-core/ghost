import StrictWalk

namespace Ghost.Links
open Opening
variable {ix : Index} {i j k n m x y z : Nat} {a : Spend.Address} {s : Spend.Store}

theorem toward {c} (hist : Indexed a s ix) (e : ix i = some c)
    (target : Entry ix j y) (later : c.key < y) :
    c.key < c.next ∧ c.next ≤ y ∧ Entry ix c.nextIndex c.next := by
  have chain := allLinked hist
  obtain ⟨_,up,next⟩ := chain.linked i c e
  have pos : positive y := ⟨by omega,bounded chain target⟩
  have h : ¬(y < c.next ∨ c.next = 0) := fun gap =>
    noSkip (indexAgreement hist) pos (j := i) ⟨c,e,later,gap⟩ target
  exact ⟨by omega,by omega,next⟩

theorem reaches (hist : Indexed a s ix) (fromKey : Entry ix i x) (toKey : Entry ix j y)
    (le : x ≤ y) : ∃ n, Walk ix i x j y n := by
  suffices aux : ∀ d, ∀ p u, y - u = d → Entry ix p u → u ≤ y → ∃ n, Walk ix p u j y n from
    aux _ i x rfl fromKey le
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro p u dist e lo
    by_cases same : u = y
    · subst u
      rw [(allLinked hist).unique p j y e toKey]
      exact ⟨0,.stay toKey⟩
    obtain ⟨c,found,rfl⟩ := e
    obtain ⟨up,hi,next⟩ := toward hist found toKey (by omega)
    obtain ⟨n,rest⟩ := ih (y-c.next) (by omega) _ _ rfl next hi
    exact ⟨n+1,.advance found up rest⟩

theorem fromSentinel (hist : Indexed a s ix) (e : Entry ix i x) :
    ∃ n, Walk ix 0 0 i x n := reaches hist (allLinked hist).base e (Nat.zero_le x)

theorem visible (hist : Indexed a s ix) (key : positive x) :
    ¬vacant s a x ↔ ∃ i n, Walk ix 0 0 i x n := by
  rw [←parity hist key]
  exact ⟨fun ⟨p,e⟩ => ⟨p,fromSentinel hist e⟩,
    fun ⟨p,_,h⟩ => ⟨p,(endpoints h).2⟩⟩

theorem closes (chain : Chain ix) (fromKey : Entry ix i x) :
    ∃ j y n c, Walk ix i x j y n ∧ ix j = some c ∧ c.next = 0 ∧ c.nextIndex = 0 := by
  suffices aux : ∀ d, ∀ p u, 2^256 - u = d → Entry ix p u →
      ∃ j y n c, Walk ix p u j y n ∧ ix j = some c ∧ c.next = 0 ∧ c.nextIndex = 0 from
    aux _ i x rfl fromKey
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rintro p u dist ⟨c,e,rfl⟩
    obtain ⟨bound,incr,next⟩ := chain.linked p c e
    rcases incr with up | last
    · obtain ⟨j,y,n,b,rest,found,high,zero⟩ := ih (2^256-c.next) (by omega) _ _ rfl next
      exact ⟨j,y,n+1,b,.advance e up rest,found,high,zero⟩
    · exact ⟨p,c.key,0,c,.stay ⟨c,e,rfl⟩,e,last,(lastLink chain e).mp last⟩

end Ghost.Links

#print axioms Ghost.Links.toward
#print axioms Ghost.Links.reaches
#print axioms Ghost.Links.fromSentinel
#print axioms Ghost.Links.visible
#print axioms Ghost.Links.closes
