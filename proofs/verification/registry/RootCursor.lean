import LiveBinding

namespace Ghost.Registry

def scan (rescue : Bool) (items : List Binding) : Nat → List Payment → Bool
  | i,[] => i == items.length
  | i,p::ps => check rescue p && items[i]? == some (node p) && scan rescue items (i+1) ps

def audited (rescue : Bool) (ps : List Payment) := ∀ p ∈ ps, Authorized rescue p

variable {rescue : Bool} {xs : List Binding} {ps : List Payment} {i : Nat}

theorem remaining {v : Binding} {tail : List Binding} :
    xs.drop i = v :: tail ↔ xs[i]? = some v ∧ xs.drop (i+1) = tail := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i => simp only [List.drop_succ_cons,List.getElem?_cons_succ]; exact ih

theorem cursor :
    scan rescue xs i ps = true ↔
      i + ps.length = xs.length ∧ xs.drop i = ps.map node ∧ audited rescue ps := by
  induction ps generalizing i with
  | nil =>
    simp only [scan,beq_iff_eq,List.length_nil,Nat.add_zero,List.map_nil]
    constructor
    · intro endAt
      rw [endAt]
      simp [audited]
    exact And.left
  | cons x tail ih =>
    simp only [scan,Bool.and_eq_true,beq_iff_eq,exactKey,ih,List.map_cons,List.length_cons,
      remaining]
    have audit : audited rescue (x::tail) ↔ Authorized rescue x ∧ audited rescue tail := by
      simp [audited]
    rw [audit,show i+(tail.length+1) = (i+1)+tail.length by omega]
    constructor
    · rintro ⟨⟨ok,atI⟩,size,rest,all⟩
      exact ⟨size,⟨atI,rest⟩,ok,all⟩
    · rintro ⟨size,⟨atI,rest⟩,ok,all⟩
      exact ⟨⟨ok,atI⟩,size,rest,all⟩

theorem noTrailing (h : scan rescue xs i ps = true) : i + ps.length = xs.length :=
  (cursor.mp h).1

theorem fromStart : scan rescue xs 0 ps = true ↔ xs = ps.map node ∧ audited rescue ps := by
  rw [cursor,List.drop_zero,Nat.zero_add]
  exact ⟨And.right,fun ⟨eq,ok⟩ => ⟨by rw [eq,List.length_map],eq,ok⟩⟩

theorem exactPosition (h : scan rescue xs i ps = true) (j : Nat) (le : j < ps.length) :
    xs[i+j]? = some ps[j].carried ∧ Authorized rescue ps[j] := by
  obtain ⟨_,eq,ok⟩ := cursor.mp h
  have good := ok ps[j] (List.getElem_mem le)
  refine ⟨?_,good⟩
  rw [←List.getElem?_drop,eq,List.getElem?_map,List.getElem?_eq_getElem le,good.1]
  rfl

end Ghost.Registry

#print axioms Ghost.Registry.remaining
#print axioms Ghost.Registry.cursor
#print axioms Ghost.Registry.noTrailing
#print axioms Ghost.Registry.fromStart
#print axioms Ghost.Registry.exactPosition
