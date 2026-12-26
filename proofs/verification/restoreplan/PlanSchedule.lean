import ExtractedFollow

namespace Ghost.RestorePlan

def assemble (w : Observations) (r : Search) : Session :=
  ⟨r.outcome, probePart w r ++ follow w r.outcome⟩

def session (w : Observations) (skipped : Skips) := assemble w (search (ask w skipped))

def shapes (s : Session) := s.exchanges.map fun e => e.request.shape
def requests (s : Session) := s.exchanges.map Exchange.request
def exchange (s : Session) (k : Kind) :=
  s.exchanges.find? fun e => decide (e.request.shape.kind = k)

def order : List Shape :=
  (List.range 22).map (shape .probe) ++
    [shape .note 22,shape .coinLeaves 23,shape .coinPage 24,
     shape .markerHint 25,shape .markerLeaves 26,shape .markerPage 27,
     shape .lookupLeaves 28,shape .lookupPage 29,shape .overflow 30]

theorem planExact : plan = order ∧ probes = 22 ∧ followUps = 9 ∧ queries = 31 ∧
    plan.map Shape.slot = List.range 31 ∧ defaultSessions = 16 := by decide

theorem schedule (w : Observations) (r : Search) : shapes (assemble w r) = plan := by
  rw [planExact.1]
  unfold shapes assemble
  simp only [probePart,List.map_append,List.map_map,Function.comp_def,probeShape]
  rfl

theorem fullLength (w : Observations) (r : Search) :
    (assemble w r).exchanges.length = 31 := by
  unfold assemble
  simp only [List.length_append,probeLength]
  rfl

theorem slots (w : Observations) (r : Search) :
    (shapes (assemble w r)).map Shape.slot = List.range 31 := by
  rw [schedule]
  exact planExact.2.2.2.2.1

theorem matchesPlan (w : Observations) (r : Search) (slot : Nat) (e : Exchange)
    (sent : (assemble w r).exchanges[slot]? = some e) :
    slot < 31 ∧ slot < 2^8 ∧ e.request.shape.slot = slot ∧
      plan[slot]? = some e.request.shape := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp sent
  rw [fullLength] at lt
  have s : (shapes (assemble w r))[slot]? = some e.request.shape := by
    rw [shapes,List.getElem?_map,sent]; rfl
  have p := List.getElem?_range lt
  rw [← slots w r,List.getElem?_map,s] at p
  exact ⟨lt,by omega,Option.some.inj p,(schedule w r) ▸ s⟩

theorem followLinked (w : Observations) (o : Outcome) {e : Exchange} (mem : e ∈ follow w o) :
    Linked w e := by
  simp only [follow,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact linked _ _ _ _

theorem allReplies (w : Observations) (skipped : Skips) {e : Exchange}
    (mem : e ∈ (session w skipped).exchanges) : Linked w e := by
  rcases List.mem_append.mp mem with p|p
  · exact probeLinked _ _ p
  · exact followLinked _ _ p

theorem paired (w : Observations) (xs : Skips) (slot : Nat) (req : Request)
    (sent : (requests (session w xs))[slot]? = some req) :
    slot < 31 ∧ plan[slot]? = some req.shape ∧ req.shape.slot = slot ∧
    ∃ pad, (session w xs).exchanges[slot]? = some ⟨req,pad,w.fetch req⟩ := by
  rw [requests,List.getElem?_map] at sent
  obtain ⟨e,hit,rfl⟩ := Option.map_eq_some_iff.mp sent
  obtain ⟨lt,_,place,shape⟩ := matchesPlan w _ _ _ hit
  have reply := (allReplies w xs (List.mem_of_getElem? hit)).1
  refine ⟨lt,shape,place,e.padding,?_⟩
  rw [← reply]
  exact hit

theorem followOnly (w : Observations) (r : Search) (k : Kind) (afterProbes : k ≠ .probe) :
    exchange (assemble w r) k = (follow w r.outcome).find? fun e => decide (e.request.shape.kind = k) := by
  have none : (probePart w r).find? (fun e => decide (e.request.shape.kind = k)) = none := by
    apply List.find?_eq_none.mpr
    intro e mem
    obtain ⟨slot,_,rfl⟩ := List.mem_map.mp mem
    simp [probeShape,shape,Ne.symm afterProbes]
  rw [exchange,assemble,List.find?_append,none]
  rfl

theorem notePair (w : Observations) (r : Search) :
    exchange (assemble w r) .note = some (noteFetch w r.outcome) ∧
    exchange (assemble w r) .coinLeaves = some (leafFetch w r.outcome) := by
  rw [followOnly w r .note (by decide), followOnly w r .coinLeaves (by decide)]
  exact ⟨rfl,rfl⟩

theorem firstProbe (w : Observations) (xs : Skips) :
    exchange (session w xs) .probe = some (realProbe w 0 0) := by
  unfold exchange session assemble probePart
  rfl

theorem overflow (w : Observations) (r : Search) :
    exchange (assemble w r) .overflow =
      some (send w 30 .overflow (some (tagRecord (w.tag 0) w.overflowBuckets))) := by
  rw [followOnly _ _ _ (by decide)]
  rfl

theorem beyondPads (w : Observations) :
    ((follow w .beyond).take 8).map Exchange.padding = List.replicate 8 true := by rfl

#print axioms planExact
#print axioms schedule
#print axioms fullLength
#print axioms slots
#print axioms matchesPlan
#print axioms followLinked
#print axioms allReplies
#print axioms paired
#print axioms followOnly
#print axioms notePair
#print axioms firstProbe
#print axioms overflow
#print axioms beyondPads

end Ghost.RestorePlan
