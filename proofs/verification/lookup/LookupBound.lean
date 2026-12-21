import LookupRead

namespace Ghost.Lookup
open Opening

variable {ix : Index} {t p : Nat} {ps : List Nat}

theorem readFrom (hist : History ix) (valid : legalTag t) (matchAt : has ix t p) :
    ∃ xs, Read ix t (some p) xs := by
  suffices aux : ∀ d p, 2^40 - p = d → has ix t p → ∃ xs, Read ix t (some p) xs from
    aux _ p rfl matchAt
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro current dist h
    obtain ⟨c,ok⟩ := existsMember h
    cases next : more t c with
    | none => exact ⟨[current],.item ok (by rw [next]; exact .stop)⟩
    | some q =>
      obtain ⟨atQ,lt,_⟩ := nextEntry hist valid ok next
      have fitsQ := atQ.1
      unfold fits at fitsQ
      obtain ⟨xs,tail⟩ := ih (2^40-q) (by omega) q rfl atQ
      exact ⟨current::xs,.item ok (by rw [next]; exact tail)⟩

theorem canFinish (hist : History ix) (valid : legalTag t) :
    ∃ xs, Completed ix t xs := by
  obtain ⟨i,c,atLow,lo⟩ := existsLow hist valid
  by_cases same : tag c.next = t
  · obtain ⟨xs,run⟩ := readFrom hist valid (firstExact hist atLow lo valid same).1.1
    exact ⟨xs,valid,i,c,atLow,lo,by rw [more,if_pos same];exact run⟩
  · exact ⟨[],valid,i,c,atLow,lo,by rw [more,if_neg same];exact .stop⟩

def witnessBytes : Nat := 2*16 + 3*5 + 5 + 40*32

def cost (xs : List Nat) := (1 + xs.length) * witnessBytes

theorem fixedProof : witnessBytes = 1332 := by decide

theorem noMatches (hist : History ix) (ok : Completed ix t ps) :
    cost ps = 1332 ↔ ¬ ∃ p, has ix t p := by
  have covers := complete hist ok
  unfold cost
  rw [fixedProof]
  constructor
  · rintro h ⟨p,hp⟩
    have pos := List.length_pos_of_mem ((covers p).mpr hp)
    omega
  · intro none
    cases ps with
    | nil => rfl
    | cons p ps => exact (none ⟨p,(covers p).mp (by simp)⟩).elim

theorem orderedEq {xs ys : List Nat}
    (x : xs.Pairwise (· < ·)) (y : ys.Pairwise (· < ·)) (same : ∀ p, p ∈ xs ↔ p ∈ ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => have := (same b).mpr (by simp); contradiction
  | cons a as ih =>
    cases ys with
    | nil => have := (same a).mp (by simp); contradiction
    | cons b bs =>
      obtain ⟨ha,sa⟩ := List.pairwise_cons.mp x
      obtain ⟨hb,sb⟩ := List.pairwise_cons.mp y
      have eq : a = b := by
        by_cases eq : a = b
        · exact eq
        have l := ha b ((List.mem_cons.mp ((same b).mpr (by simp))).resolve_left (Ne.symm eq))
        have r := hb a ((List.mem_cons.mp ((same a).mp (by simp))).resolve_left eq)
        omega
      subst b
      have tail : ∀ q, q ∈ as ↔ q ∈ bs := by
        intro q
        constructor
        · intro e
          exact (List.mem_cons.mp ((same q).mp (by simp [e]))).resolve_left
            (Nat.ne_of_gt (ha q e))
        · intro e
          exact (List.mem_cons.mp ((same q).mpr (by simp [e]))).resolve_left
            (Nat.ne_of_gt (hb q e))
      rw [ih sa sb tail]

theorem appended {u q lo old} (add : Insertion ix lo (q+1) (key u q) old) (ok : fits q) :
    has (insertCell ix lo (q+1) (key u q) 0 old) t p ↔ has ix t p ∨ (t = u ∧ p = q) := by
  unfold has
  rw [Links.updated add]
  constructor
  · rintro ⟨fp,⟨_,eq⟩|prior⟩
    · exact Or.inr ((separates fp ok).mp eq)
    · exact Or.inl ⟨fp,prior⟩
  · rintro (⟨fp,prior⟩|⟨rfl,rfl⟩)
    · exact ⟨fp,Or.inr prior⟩
    · exact ⟨ok,Or.inl ⟨rfl,rfl⟩⟩

-- Extension by any number of unrelated pairs, in any tag order.
inductive Other (t : Nat) (ix : Index) : Index → Prop where
  | base : Other t ix ix
  | grow {next lo u q old} (prior : Other t ix next) (diff : t ≠ u)
      (valid : legalTag u) (ok : fits q) (add : Insertion next lo (q+1) (key u q) old) :
      Other t ix (insertCell next lo (q+1) (key u q) 0 old)

theorem unchanged {next} (steps : Other t ix next) (hist : History ix) :
    History next ∧ ∀ p, has next t p ↔ has ix t p := by
  induction steps with
  | base => exact ⟨hist,fun _ => Iff.rfl⟩
  | grow _ diff valid ok add ih =>
    refine ⟨.put ih.1 valid ok add,fun p => ?_⟩
    rw [appended add ok,ih.2]
    simp [diff]

theorem independentOfHistory {next qs} (steps : Other t ix next) (hist : History ix)
    (prior : Completed ix t ps) (later : Completed next t qs) :
    ps = qs ∧ cost ps = cost qs := by
  obtain ⟨new,iff⟩ := unchanged steps hist
  have eq := orderedEq (exactlyOnce hist prior).2.1 (exactlyOnce new later).2.1
    (fun q => (complete hist prior q).trans ((iff q).symm.trans (complete new later q).symm))
  exact ⟨eq,congrArg cost eq⟩

end Ghost.Lookup

#print axioms Ghost.Lookup.readFrom
#print axioms Ghost.Lookup.canFinish
#print axioms Ghost.Lookup.fixedProof
#print axioms Ghost.Lookup.noMatches
#print axioms Ghost.Lookup.orderedEq
#print axioms Ghost.Lookup.appended
#print axioms Ghost.Lookup.unchanged
#print axioms Ghost.Lookup.independentOfHistory
