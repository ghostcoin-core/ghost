import StateHistory
import CallJournal

namespace Ghost.VMFinal

open Ghost.StateFinal
open Ghost.VMCalls (Work)

-- The original VM work tree already contains the actual edit order,
-- addresses and scope outcomes. Preserve that structure during execution.
def writes (owner : Nat) : Work → Writes
  | .skip => []
  | .edit (.storage a k v) => if a = owner then [(k,v)] else []
  | .edit _ => []
  | .pair left right => writes owner left ++ writes owner right
  | .scope failed body => if failed then [] else writes owner body

structure Store where
  key : Key
  value : Word
  current : Word
  original : Word
  deriving DecidableEq, Repr

structure Run where
  cells : Table
  entries : Writes := []
  stores : List Store := []

-- Record the getter results at every executed SetState. Failed scopes
-- still execute each edit and write prevalues back to the dirty map.
def run (source : Backend) (cleared : Bool) (owner : Nat) (t : Table) : Work → Run
  | .skip => ⟨t,[],[]⟩
  | .edit (.storage a k v) =>
    if a = owner then
      let change := nodeWrite source cleared t k v
      ⟨change.1,change.2.toList,[⟨k,v,(nodeGet source cleared (t k)).value,
        (nodeCommitted source cleared (t k)).value⟩]⟩
    else ⟨t,[],[]⟩
  | .edit _ => ⟨t,[],[]⟩
  | .pair left right =>
    let x := run source cleared owner t left
    let y := run source cleared owner x.cells right
    ⟨y.cells,x.entries ++ y.entries,x.stores ++ y.stores⟩
  | .scope failed body =>
    let x := run source cleared owner t body
    if failed then ⟨nodeRevert x.cells x.entries,[],x.stores⟩ else x

-- A suffix can leave physically dirty words behind after undo. Require
-- recovery of their logical values and stable pending layer, not equality
-- of internal maps. This permits undo to compose at arbitrary depth.
structure Exact (c : Bool) (t : Table) (xs : Writes) (r : Run) : Prop where
  ready : BatchOK c t xs r.cells r.entries
  restore : ∀ u, Recovery c r.cells u → Recovery c t (nodeRevert u r.entries)
  original : ∀ x ∈ r.stores, x.original = committed (t x.key)

variable {c : Bool} {t u : Table} {x y : Run} {xs ys : Writes}

theorem empty (h : All c t) : Exact c t [] ⟨t,[],[]⟩ :=
  ⟨⟨h,.refl _,rfl,fun _ => rfl⟩,fun _ recovered => recovered,by simp⟩

theorem store (source : Backend) (h : All c t) (owner k v : Nat) :
    Exact c t [(k,v)] (run source c owner t (.edit (.storage owner k v))) := by
  have one := write source h k v
  have row := (committedRead source (h k)).value
  simp only [run,↓reduceIte]
  refine ⟨⟨one.good,one.reach,one.value,?_⟩,fun _ later => undoStep one later,?_⟩
  · intro nil
    rcases one.record with first|last
    · exact first.2
    · simp [last.1] at nil
  · simpa using row

theorem combine (first : Exact c t xs x) (second : Exact c x.cells ys y) :
    Exact c t (xs ++ ys)
      ⟨y.cells,x.entries ++ y.entries,x.stores ++ y.stores⟩ := by
  refine ⟨⟨second.ready.good,first.ready.reach.trans second.ready.reach,?_,?_⟩,?_,?_⟩
  · simp [second.ready.value,first.ready.value,patch,List.foldl_append]
  · intro quiet
    obtain ⟨left,right⟩ := List.append_eq_nil_iff.mp quiet
    exact (second.ready.noLog right).trans (first.ready.noLog left)
  · intro v ok
    simp only [nodeRevert,List.foldr_append]
    exact first.restore _ (second.restore v ok)
  · intro item mem
    rcases List.mem_append.mp mem with before|after
    · exact first.original item before
    · exact (second.original item after).trans (first.ready.reach item.key).committed

theorem unwind (attempt : Exact c t xs x) :
    Exact c t [] ⟨nodeRevert x.cells x.entries,[],x.stores⟩ := by
  have undone := attempt.restore x.cells ⟨attempt.ready.good,.refl _,rfl⟩
  refine ⟨⟨undone.good,undone.reach,undone.value,fun _ => undone.value⟩,?_,attempt.original⟩
  intro v later
  exact ⟨later.good,undone.reach.trans later.reach,later.value.trans undone.value⟩

theorem replay (source : Backend) (h : All c t) (owner : Nat) (work : Work) :
    Exact c t (writes owner work) (run source c owner t work) := by
  induction work generalizing t with
  | skip => exact empty h
  | edit edit =>
    cases edit with
    | storage a k v =>
      by_cases eq : a = owner
      · subst a
        rw [writes,if_pos rfl]
        exact store source h owner k v
      · simp only [writes,run,if_neg eq]; exact empty h
    | _ => exact empty h
  | pair a b left right =>
    have first := left h
    exact combine first (right first.ready.good)
  | scope failed body ih =>
    cases failed with
    | false => exact ih h
    | true => exact unwind (ih h)

theorem originalRead (source read : Backend) {a : Account} (h : Well a)
    (live : a.live) (owner : Nat) (work : Work) :
    let r := run source a.cleared owner a.cells work
    (∀ row ∈ r.stores, row.original = getCommitted read a row.key) ∧
    (∀ k, (nodeCommitted read a.cleared (r.cells k)).value = getCommitted read a k) ∧
    (∀ k, (nodeGet read a.cleared (r.cells k)).value =
        patch (view a).values (writes owner work) k) := by
  have exactRun := replay source h.good owner work
  refine ⟨?_,?_,?_⟩
  · intro row mem
    rw [exactRun.original row mem,getCommitted,if_pos live]
    exact (committedRead read (h.good _)).value.symm
  · intro k
    rw [getCommitted,if_pos live]
    exact ((committedRead read (exactRun.ready.good k)).value.trans
      (exactRun.ready.reach k).committed).trans (committedRead read (h.good k)).value.symm
  · intro k
    exact (latestRead read (exactRun.ready.good k)).value.trans
      (congrFun exactRun.ready.value k)

end Ghost.VMFinal

#print axioms Ghost.VMFinal.empty
#print axioms Ghost.VMFinal.store
#print axioms Ghost.VMFinal.combine
#print axioms Ghost.VMFinal.unwind
#print axioms Ghost.VMFinal.replay
#print axioms Ghost.VMFinal.originalRead
