import StepBatch

namespace Ghost.HeaderStep

open Ghost.HeaderParse

/-- Every held record has a route ending at that record. Each element
    names a held record with the correct height and predecessor. -/
structure Route (s : State) (b : Block) : Prop where
  linked : Best.Linked (graph s) b.route
  last : b.route.getLast? = some b.id
  present : ∀ i ∈ b.route, ∃ old, lookup s.held i = some old
  bounded : b.total ≤ Clock.maxValue

structure Consistent (s : State) : Prop where
  tip : lookup s.held s.tip.id = some s.tip
  routes : ∀ {id b}, lookup s.held id = some b → Route s b
  greatest : ∀ {id b}, lookup s.held id = some b → b.total ≤ s.tip.total

def trust (id : Nat) (raw : Bytes) (parent height time work : Nat) : State :=
  let root : Block := ⟨id,raw,parent,height,time,work,[id]⟩
  ⟨[root],root,id,height⟩

variable {s : State} {p old b : Block} {c : Inputs} {check : Bool} {h : Parsed} {total : Nat}

theorem trusted {id : Nat} {raw : Bytes} {parent height time work : Nat}
    (bound : work ≤ Clock.maxValue) : Consistent (trust id raw parent height time work) := by
  let root : Block := ⟨id,raw,parent,height,time,work,[id]⟩
  have only : ∀ {i b}, lookup [root] i = some b → b = root := by
    intro i b hit
    rw [lookup_cons] at hit
    split at hit
    · exact (Option.some.inj hit).symm
    · contradiction
  refine ⟨lookup_current [] root,?_,?_⟩
  · intro i b hit
    rw [only hit]
    refine ⟨⟨rfl,?_,?_⟩,rfl,?_,bound⟩
    · intro j x member
      cases j with
      | zero =>
        have eq : id = x := Option.some.inj member
        subst x
        simp [trust,graph,lookup]
      | succ j => simp [root] at member
    · intro j x member
      simp [root] at member
    · intro j member
      have eq : j = id := by simpa [root] using member
      subst j
      exact ⟨root,lookup_current [] root⟩
  · intro i b hit
    rw [only hit]
    exact Nat.le_refl _

theorem inserted_route (oldRoute : Route s old) (fresh : lookup s.held b.id = none) :
    Route (stored s b) old := by
  have same : ∀ i ∈ old.route, lookup (b :: s.held) i = lookup s.held i := by
    intro i member
    obtain ⟨_,hit⟩ := oldRoute.present i member
    exact (retained fresh hit).trans hit.symm
  refine ⟨⟨oldRoute.linked.base,?_,?_⟩,oldRoute.last,?_,oldRoute.bounded⟩
  · intro j i mem
    have h := oldRoute.linked.number mem
    simp only [graph,stored,same i (List.mem_iff_getElem?.mpr ⟨j,mem⟩)]
    exact h
  · intro j i mem
    have h := oldRoute.linked.parent mem
    simp only [graph,stored,same i (List.mem_iff_getElem?.mpr ⟨j+1,mem⟩)]
    exact h
  · intro i mem
    obtain ⟨_,hit⟩ := oldRoute.present i mem
    exact ⟨_,retained fresh hit⟩

theorem fresh_route (consistent : Consistent s) (ok : Ready c check s h p total)
    (positive : 0 < threshold c h) :
    Route (stored s (child p h total)) (child p h total) := by
  have prior := inserted_route (b:=child p h total) (consistent.routes ok.2.1) ok.1
  have next := selected_child ok positive prior.last prior.linked
  refine ⟨Best.connected next,?_,?_,ok.2.2.1.2.2.2.2.2.2⟩
  · simp [child]
  · intro i mem
    rcases List.mem_append.mp mem with old|new
    · exact prior.present _ old
    · have eq : i = name h := by simpa using new
      subst i
      exact ⟨_,lookup_current _ (child p h total)⟩

theorem aligned_selection (consistent : Consistent s) (ok : Ready c check s h p total)
    (positive : 0 < threshold c h) :
    let b := child p h total
    let best := Best.admit (graph (stored s b)) s.tip.route p.route (name h)
    (publish s b).1.tip.route = best.active ∧ (publish s b).2 = status best.change := by
  have tip := consistent.routes consistent.tip
  have active := inserted_route (b:=child p h total) tip ok.1
  have prior := inserted_route (b:=child p h total) (consistent.routes ok.2.1) ok.1
  exact selection ok.1 consistent.tip tip.last active.linked
    (selected_child ok positive prior.last prior.linked)

theorem publication (s : State) (b : Block) :
    (publish s b).1 = { stored s b with tip := if b.total ≤ s.tip.total then s.tip else b } := by
  unfold publish loses
  repeat' split
  all_goals first | rfl | contradiction

theorem publish_consistent (consistent : Consistent s) (fresh : lookup s.held b.id = none)
    (route : Route (stored s b) b) : Consistent (publish s b).1 := by
  have inserted : ∀ {i old}, lookup (b :: s.held) i = some old →
      Route (stored s b) old ∧ old.total ≤ max s.tip.total b.total := by
    intro i old hit
    rw [lookup_cons] at hit
    split at hit
    · obtain rfl := Option.some.inj hit
      exact ⟨route,Nat.le_max_right _ _⟩
    · exact ⟨inserted_route (consistent.routes hit) fresh,
        Nat.le_trans (consistent.greatest hit) (Nat.le_max_left _ _)⟩
  refine ⟨?_,?_,?_⟩
  · rw [published_tip,published_record]
    split
    · exact retained fresh consistent.tip
    · exact lookup_current _ _
  · rw [publication]
    intro i old hit
    have prior := (inserted hit).1
    exact ⟨prior.linked,prior.last,prior.present,prior.bounded⟩
  · rw [published_total,published_record]
    exact fun hit => (inserted hit).2

def Positive (c : Inputs) := ∀ n t, 0 < c.required n t

theorem preserves {next : State} {a : Added} (consistent : Consistent s) (positive : Positive c)
    (ok : add c check s h = .ok (next,a)) :
    Consistent next ∧ next.pin = s.pin ∧ next.start = s.start := by
  rcases add_exact.mp ok with ⟨_,pair⟩|⟨p,total,ready,update⟩
  · rw [← (Prod.mk.inj pair).1]
    exact ⟨consistent,rfl,rfl⟩
  · rw [← show (publish s (child p h total)).1 = next from congrArg Prod.fst update]
    have linked := fresh_route consistent ready (positive _ _)
    refine ⟨publish_consistent consistent ready.1 linked,?_⟩
    rw [publication]
    exact ⟨rfl,rfl⟩

theorem reachable {next : State} {hs : List Parsed} {results : List Added}
    (steps : Steps c s hs next results) (consistent : Consistent s) (positive : Positive c) :
    Consistent next ∧ next.pin = s.pin ∧ next.start = s.start := by
  induction steps with
  | empty => exact ⟨consistent,rfl,rfl⟩
  | next ok _ ih =>
    obtain ⟨valid,pin,start⟩ := preserves consistent positive ok
    obtain ⟨last,after,height⟩ := ih valid
    exact ⟨last,after.trans pin,height.trans start⟩

theorem batch_consistent {workers : Nat} {hs : List Parsed} (consistent : Consistent s)
    (positive : Positive c) (keys : Compatible c workers s hs) :
    let next := (batch c workers s hs).state
    Consistent next ∧ next.pin = s.pin ∧ next.start = s.start := by
  rw [batch_exact keys]
  exact reachable (admitted_prefix c s hs).1 consistent positive

theorem no_duplicate_ids {next : State} {a : Added} (ok : add c check s h = .ok (next,a))
    (unique : (s.held.map Block.id).Nodup) : (next.held.map Block.id).Nodup := by
  rcases add_exact.mp ok with ⟨_,pair⟩|⟨p,total,ready,update⟩
  · rw [← (Prod.mk.inj pair).1]
    exact unique
  · rw [← show (publish s (child p h total)).1 = next from congrArg Prod.fst update,
      published_record,List.map_cons,List.nodup_cons]
    refine ⟨?_,unique⟩
    obtain ⟨fresh,_⟩ := ready
    intro mem
    obtain ⟨old,held,eq⟩ := List.mem_map.mp mem
    have absent := List.find?_eq_none.mp fresh old held
    exact absent (beq_iff_eq.mpr eq)

#print axioms trusted
#print axioms inserted_route
#print axioms fresh_route
#print axioms aligned_selection
#print axioms publication
#print axioms publish_consistent
#print axioms preserves
#print axioms reachable
#print axioms batch_consistent
#print axioms no_duplicate_ids

end Ghost.HeaderStep
