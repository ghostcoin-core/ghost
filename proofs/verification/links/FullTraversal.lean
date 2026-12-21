import Reachable

namespace Ghost.Links
open Opening

variable {ix : Index} {i j k n m x y z : Nat} {a : Spend.Address} {s : Spend.Store}

theorem oneLength {t} (p : Walk ix i x j y n) (q : Walk ix i t j y m) :
    n = m := by
  induction p generalizing t m with
  | stay => exact (noLoop q).symm
  | advance e up rest ih =>
    cases q with
    | stay =>
      have bad := noLoop (Walk.advance e up rest)
      omega
    | advance f _ tail =>
      rw [e] at f
      cases f
      exact congrArg Nat.succ (ih tail)

theorem commonRank (chain : Chain ix)
    (p : Walk ix 0 0 i x n) (q : Walk ix 0 0 j y m) :
    x = y ↔ n = m := by
  constructor
  · rintro rfl
    have same := chain.unique i j x (endpoints p).2 (endpoints q).2
    subst j
    exact oneLength p q
  · rintro rfl
    exact (deterministic p q).2

theorem strictRank (hist : Indexed a s ix)
    (p : Walk ix 0 0 i x n) (q : Walk ix 0 0 j y m) (lt : x < y) : n < m := by
  obtain ⟨k,segment⟩ := reaches hist (endpoints p).2 (endpoints q).2 (Nat.le_of_lt lt)
  have length := oneLength (join p segment) q
  have positive : k ≠ 0 := by
    rintro rfl
    have eq := (deterministic segment (Walk.stay (endpoints p).2)).2
    omega
  omega

theorem orderAgrees (hist : Indexed a s ix)
    (p : Walk ix 0 0 i x n) (q : Walk ix 0 0 j y m) :
    x < y ↔ n < m := by
  refine ⟨strictRank hist p q,fun lt => ?_⟩
  have larger := strictRank hist q p
  have eq := commonRank (allLinked hist) p q
  omega

def Last (ix : Index) (j y : Nat) := ∃ c, ix j = some c ∧ c.key = y ∧ c.next = 0

theorem greatest (hist : Indexed a s ix) (ends : Last ix j y) (found : Entry ix i x) :
    x ≤ y := by
  obtain ⟨c,e,rfl,last⟩ := ends
  apply Nat.le_of_not_gt
  intro h
  have lt := (toward hist e found (by omega)).1
  omega

theorem onlyLast (hist : Indexed a s ix) (left : Last ix i x) (right : Last ix j y) :
    i = j ∧ x = y := by
  obtain ⟨c,e,eq,endL⟩ := left
  obtain ⟨d,f,dk,endR⟩ := right
  have hx : Entry ix i x := ⟨_,e,eq⟩
  have hy : Entry ix j y := ⟨_,f,dk⟩
  have same := Nat.le_antisymm (greatest hist ⟨d,f,dk,endR⟩ hx) (greatest hist ⟨c,e,eq,endL⟩ hy)
  exact ⟨(allLinked hist).unique i j x hx (same.symm ▸ hy),same⟩

theorem complete (hist : Indexed a s ix) :
    ∃ j y n, Walk ix 0 0 j y n ∧ Last ix j y ∧
      (∀ i x, Entry ix i x → ∃ m, m ≤ n ∧ Walk ix 0 0 i x m ∧ Walk ix i x j y (n-m)) := by
  have chain := allLinked hist
  obtain ⟨j,y,n,c,path,found,last,_⟩ := closes chain chain.base
  obtain ⟨d,e,key⟩ := (endpoints path).2
  rw [found] at e
  cases e
  have terminal : Last ix j y := ⟨c,found,key,last⟩
  refine ⟨j,y,n,path,terminal,?_⟩
  intro i x h
  obtain ⟨m,p⟩ := fromSentinel hist h
  obtain ⟨k,q⟩ := reaches hist h ⟨c,found,key⟩ (greatest hist terminal h)
  have size := oneLength (join p q) path
  exact ⟨m,by omega,p,by rwa [show n-m = k by omega]⟩

end Ghost.Links

#print axioms Ghost.Links.oneLength
#print axioms Ghost.Links.commonRank
#print axioms Ghost.Links.strictRank
#print axioms Ghost.Links.orderAgrees
#print axioms Ghost.Links.greatest
#print axioms Ghost.Links.onlyLast
#print axioms Ghost.Links.complete
