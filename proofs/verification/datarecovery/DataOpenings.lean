import DataLifecycle

namespace Ghost.DataRecovery
open Ghost.Recovery

-- An independent ordered specification. Examine each decoded note in
-- receipt order, keeping the first valid occurrence of each marker.
instance validDecision (l : Leaf) (d : Decoded) : Decidable (correct l d) := by
  unfold correct
  infer_instance

def uniqueOpening (xs : List Opening) (x : Entry) : List Opening :=
  match x.decode with
  | .opened d =>
    if correct x.leaf d ∧ d.marker ∉ xs.map Opening.marker then xs ++ [openedItem x d] else xs
  | _ => xs

def addOpening (xs : List Opening) : Event → List Opening
  | .append x => uniqueOpening (if x.tree ≠ 0 ∧ x.position = 0 then [] else xs) x
  | _ => xs

def desired (xs : List Opening) (fs : List Frame) :=
  fs.foldl (fun acc f => f.events.foldl addOpening acc) xs

def Indexed (s : Scan) (xs : List Opening) : Prop :=
  s.items = xs ∧ ∀ m, s.prior m = none ↔ m ∉ xs.map Opening.marker

-- A deferred note error may leave a partial index. It can only be used
-- once a selected rollover has reset both the error and the index.
def Represents (s : Scan) (xs : List Opening) : Prop :=
  s.pending = none → Indexed s xs

variable {s t : Scan} {xs : List Opening} {x : Entry} {decoded : Decoded}

theorem emptyIndex : Represents {} [] := by simp [Represents,Indexed]

theorem uniqueIf (fromNote : x.decode = .opened decoded) (h : Indexed s xs) :
    uniqueOpening xs x =
      if scan s.prior x.leaf (some decoded) = .found then xs ++ [openedItem x decoded] else xs := by
  simp [uniqueOpening,fromNote,acceptIff,h.2]

theorem exactTry (h : Indexed s xs) (x : Entry) : Represents (tryNote s x) (uniqueOpening xs x) := by
  intro clear
  cases salt : x.leaf.salt with
  | none => simp [tryNote,salt] at clear
  | some value =>
    cases dec : x.decode with
    | foreign => simpa [tryNote,salt,dec,uniqueOpening] using h
    | malformed => simp [tryNote,salt,dec] at clear
    | opened d =>
      rw [uniqueIf dec h]
      cases result : scan s.prior x.leaf (some d) with
      | malformed | mismatch | conflict => simp [tryNote,salt,dec,result] at clear
      | skip => simpa [tryNote,salt,dec,result] using h
      | found =>
        simp only [tryNote,salt,dec,Option.isNone_some,Bool.false_eq_true,if_false,result,if_true]
        refine ⟨by simp [h.1],?_⟩
        intro m
        by_cases same : m = d.marker
        · simp [openedItem, remember, same]
        · simp [openedItem, remember, same,h.2]

theorem resetIndex (h : Represents s xs) (x : Entry) :
    Represents (resetTree s true x) (if x.tree ≠ 0 ∧ x.position = 0 then [] else xs) := by
  have same : restart x.tree x.position = true ↔ x.tree ≠ 0 ∧ x.position = 0 := by
    simp [restart,and_comm]
  simp only [resetTree, same]
  split
  · simp [Represents,Indexed]
  exact h

theorem projectedAppend (h : Represents s xs) (inside : through height target = true)
    (ok : appendEntry s height target x = some t) :
    Represents t (addOpening xs (.append x)) := by
  have reset := resetIndex h x
  simp only [appendEntry,inside,Bool.true_and] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  cases ok
  unfold addOpening
  cases pending : (resetTree s true x).pending with
  | none =>
    simpa [Represents,Indexed,pending] using exactTry (reset pending) x
  | some e => simp [Represents,pending]

theorem projectedBatch {events : List Event} (h : Represents s xs) (inside : through height target = true)
    (ok : (readBatch height target s events).1 = some t) :
    Represents t (events.foldl addOpening xs) := by
  induction events generalizing s xs with
  | nil => cases ok; exact h
  | cons event es ih =>
    cases event with
    | bad => contradiction
    | spend _ _ => exact ih h ok
    | append item =>
      cases e : appendEntry s height target item with
      | none => simp [readBatch,e] at ok
      | some fresh =>
        rw [readBatch,e] at ok
        exact ih (projectedAppend h inside e) ok

theorem uniqueMarkers (h : (xs.map Opening.marker).Nodup) (x : Entry) :
    ((uniqueOpening xs x).map Opening.marker).Nodup := by
  cases dec : x.decode with
  | opened d =>
    simp only [uniqueOpening,dec]
    split
    · rename_i fresh
      simp only [List.map_append,List.map_singleton,List.nodup_append]
      refine ⟨h,by simp,?_⟩
      intro a hit b mem same
      rw [List.mem_singleton.mp mem] at same
      change a = d.marker at same
      exact fresh.2 (same ▸ hit)
    exact h
  | _ => simpa [uniqueOpening,dec] using h

theorem uniqueBatch (h : (xs.map Opening.marker).Nodup) (events : List Event) :
    ((events.foldl addOpening xs).map Opening.marker).Nodup := by
  induction events generalizing xs with
  | nil => exact h
  | cons action rest ih =>
    apply ih
    cases action with
    | append item => apply uniqueMarkers; split <;> simp [h]
    | _ => exact h

theorem uniqueWindow (h : (xs.map Opening.marker).Nodup) (fs : List Frame) :
    ((desired xs fs).map Opening.marker).Nodup := by
  induction fs generalizing xs with
  | nil => exact h
  | cons f fs ih => exact ih (uniqueBatch h f.events)


variable {old : State} {f : Frame} {fs : List Frame} {pred : Predecessor} {q : Plan} {network : Nat}

theorem projectedBlock (ok : (step pred q old f).error = none)
    (inside : through f.boundary.height q.height = true) (h : Represents old.scan xs) :
    Represents (step pred q old f).state.scan (f.events.foldl addOpening xs) := by
  obtain ⟨linked,valid,read,_⟩ := acceptedBlock.mp ok
  obtain ⟨_,decoded⟩ := Option.isSome_iff_exists.mp read
  simp only [step,linked,valid,Bool.not_true,Bool.false_eq_true,if_false,decoded,Option.getD_some]
  exact projectedBatch h inside decoded

theorem projectedWindow (ok : (replay pred q old fs).error = none)
    (inside : ∀ b ∈ fs.map block, through b.atBlock.height q.height = true)
    (h : Represents old.scan xs) : Represents (replay pred q old fs).state.scan (desired xs fs) := by
  induction fs generalizing old xs with
  | nil => exact h
  | cons f fs ih =>
    obtain ⟨one,tail⟩ := replayCons ok
    rw [tail] at ok ⊢
    exact ih ok (fun b mem => inside b (List.mem_cons_of_mem _ mem))
      (projectedBlock one (inside (block f) List.mem_cons_self) h)

theorem selectedOpenings (ok : (refresh pred network q old fs).error = none)
    (h : Represents old.scan xs) :
    Indexed (runTrial pred q old fs).first.state.scan (desired xs (window q old fs)) := by
  have inside := (selectedExactly ok).1
  have clear := (coversBoth ok).2.2.2.2.2
  change failureOf network q old (runTrial pred q old fs) = none at ok
  exact projectedWindow (successIff.mp ok).2.1 inside h clear

theorem exactRecovery {prior : Spends} (aligned : Aligned old.index prior)
    (h : Represents old.scan xs) (ok : (refresh pred network q old fs).error = none) :
    let result := refresh pred network q old fs
    let expected := desired xs (window q old fs)
    Indexed result.saved.scan expected ∧
    result.rows = expected.map (record (view q) (runTrial pred q old fs).last.state.index) := by
  obtain ⟨saved,rows⟩ := successRetainsSelection aligned ok
  have found := selectedOpenings ok h
  exact ⟨by rw [saved]; exact found, by rw [((recordSuccess _ _ _).mp rows).2,found.1]⟩

theorem completeFromGenesis {g a b : Nat}
    (ok : (refresh pred network q (genesis g a b) fs).error = none) :
    let actual := (refresh pred network q (genesis g a b) fs).rows
    let expected := desired [] (window q (genesis g a b) fs)
    actual.map Record.item = expected ∧
    (actual.map (fun r => r.item.marker)).Nodup := by
  have eq := (exactRecovery initialAligned emptyIndex ok).2
  dsimp only
  rw [eq,List.map_map,List.map_map]
  exact ⟨List.map_id _, uniqueWindow (xs := []) (by simp) _⟩

theorem extendOpeningHistory {prior : Spends} {previous : List Frame}
    (aligned : Aligned old.index prior) (h : Represents old.scan xs)
    (first : (refresh pred network q old previous).error = none)
    (later : (refresh pred network r (refresh pred network q old previous).saved fs).error = none) :
    let saved := (refresh pred network q old previous).saved
    let whole := window q old previous ++ window r saved fs
    let out := refresh pred network r saved fs
    out.rows.map Record.item = desired xs whole ∧ Indexed out.saved.scan (desired xs whole) := by
  have indexed := (exactRecovery aligned h first).1
  have updated := (savedIndex aligned first).2.2
  obtain ⟨good,eq⟩ := exactRecovery updated (fun _ => indexed) later
  dsimp only
  rw [eq,List.map_map]
  simp only [desired,List.foldl_append]
  exact ⟨List.map_id _,good⟩

#print axioms emptyIndex
#print axioms uniqueIf
#print axioms exactTry
#print axioms resetIndex
#print axioms projectedAppend
#print axioms projectedBatch
#print axioms uniqueMarkers
#print axioms uniqueBatch
#print axioms uniqueWindow
#print axioms projectedBlock
#print axioms projectedWindow
#print axioms selectedOpenings
#print axioms exactRecovery
#print axioms completeFromGenesis
#print axioms extendOpeningHistory

end Ghost.DataRecovery
