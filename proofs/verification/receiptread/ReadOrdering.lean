import ReadVisits

namespace Ghost.ReceiptRead
open HeaderParse

theorem appendEvents (a s i) (left right : List Log) :
    events a s i (left ++ right) = events a s i left ++ events a s (i+left.length) right := by
  induction left generalizing i with
  | nil => simp [events]
  | cons l ls ih =>
    rw [List.cons_append,events,events,ih,List.length_cons,show i+(ls.length+1) = i+1+ls.length by omega]
    split <;> simp

theorem eventIndex {a s i rows v} :
    v ∈ events a s i rows ↔
      ∃ j l, rows[j]? = some l ∧ l.address = a ∧ v = ⟨i+j,s,l⟩ := by
  induction rows generalizing i v with
  | nil => simp [events]
  | cons l ls ih =>
    rw [events]
    constructor
    · intro m
      by_cases addr : l.address = a
      · rw [if_pos addr] at m
        rcases List.mem_cons.mp m with here | rest
        · exact ⟨0,l,rfl,addr,here⟩
        · obtain ⟨j,k,x,e,h⟩ := ih.mp rest
          exact ⟨j+1,k,x,e,by rw [show i+(j+1)=i+1+j by omega,h]⟩
      · rw [if_neg addr] at m
        obtain ⟨j,k,x,e,h⟩ := ih.mp m
        exact ⟨j+1,k,x,e,by rw [show i+(j+1)=i+1+j by omega,h]⟩
    · rintro ⟨j,k,x,e,rfl⟩
      cases j with
      | zero =>
        have z : l = k := Option.some.inj x
        subst k
        simp [e]
      | succ j =>
        have found := (ih (i := i+1) (v := ⟨i+1+j,s,k⟩)).mpr ⟨j,k,x,e,rfl⟩
        rw [show i+(j+1)=i+1+j by omega]
        split <;> simp [found]

theorem rejectedAfter {raw rows tail l rest a s f i fuel} (p : Prefix raw rows tail)
    (next : Step tail l rest) (budget : raw.length ≤ fuel)
    (allowed : Permits f (events a s i rows)) (addr : l.address = a)
    (no : f ⟨i+rows.length,s,l⟩ = false) :
    scan a s f fuel raw i =
      ⟨.refused,i+rows.length,events a s i rows ++ [⟨i+rows.length,s,l⟩]⟩ := by
  rw [scanPrefix p budget allowed]
  have size := prefixSize p
  have positive := stepSmaller next
  cases c : fuel-rows.length with
  | zero => omega
  | succ => rw [stepScan next]; simp [notify,selected,addr,no,prepend]

theorem malformedAfter {raw rows tail a s f i fuel} (p : Prefix raw rows tail)
    (budget : raw.length ≤ fuel) (allowed : Permits f (events a s i rows))
    (left : tail ≠ []) (bad : takeLog tail = none) :
    scan a s f fuel raw i = ⟨.malformed,i+rows.length,events a s i rows⟩ := by
  rw [scanPrefix p budget allowed]
  have size := prefixSize p
  have positive : 0 < tail.length := by cases tail <;> simp_all
  have ne : tail.isEmpty = false := by simp [left]
  cases c : fuel-rows.length with
  | zero => omega
  | succ => rw [scan,ne,if_neg (by decide),bad]; simp [prepend]

theorem noHiddenCalls {a f raw n visits}
    (ok : readReceipt a f raw = ⟨.done,n,visits⟩) :
    ∀ v ∈ visits, v.index < n ∧ v.log.address = a ∧ f v = true := by
  obtain ⟨h,logs,_,_,rfl,rfl,held⟩ := receiptIff.mp ok
  intro v member
  have hit := held _ member
  obtain ⟨j,l,found,addr,rfl⟩ := eventIndex.mp member
  have lt : j < logs.length := by
    apply Classical.byContradiction
    intro h
    rw [List.getElem?_eq_none (Nat.le_of_not_gt h)] at found
    contradiction
  exact ⟨by simpa using lt,addr,hit⟩

#print axioms appendEvents
#print axioms eventIndex
#print axioms rejectedAfter
#print axioms malformedAfter
#print axioms noHiddenCalls

end Ghost.ReceiptRead
