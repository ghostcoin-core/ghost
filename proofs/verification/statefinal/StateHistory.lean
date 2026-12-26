import StateExecute

namespace Ghost.StateFinal

variable {a : Account}

structure Rooted (a b : Account) : Prop where
  well : Well b
  same : view b = view a
  done : b.waiting = false
  image : ∀ k, (b.cells k).trie = (view a).values k

theorem rootLive (h : Well a) (live : a.live = true) :
    Rooted a {a with waiting := false,cells := fun k => (nodeUpdate (a.cells k)).1} := by
  have f := fun k => flush (h.good k)
  have latestVal : ∀ k, latest (nodeUpdate (a.cells k)).1 = latest (a.cells k) := by
    intro k
    simp only [latest,committed,(f k).dirty,(f k).pending,(f k).trie,Option.getD_none]
  refine ⟨⟨fun k => (f k).good,fun k => ?_,fun _ k => ?_,by simp [live],by simp [live]⟩,
    ?_,rfl,fun k => (f k).trie⟩
  · simp [latest,(f k).dirty]
  · simp [committed,(f k).pending]
  · exact congrArg (View.mk a.live) (funext latestVal)

theorem rootDeleted (h : Well a) (dead : a.live = false) :
    Rooted a {a with waiting := false} := by
  have image : ∀ k, (a.cells k).trie = book a.cells k := by
    intro k
    rw [h.missing dead,h.hidden dead]
    rfl
  refine ⟨⟨h.good,h.settled,fun _ k => ?_,h.missing,h.hidden⟩,rfl,rfl,image⟩
  exact ((h.settled k).symm.trans (image k).symm)

theorem root (h : Well a) : Rooted a (nodeRoot a) := by
  unfold nodeRoot
  split
  · split
    next live => exact rootLive h live
    next dead => exact rootDeleted h (by simpa using dead)
  next no =>
    have quiet : a.waiting = false := by simpa using no
    exact ⟨h,rfl,quiet,fun k => ((h.settled k).trans (h.quiet quiet k)).symm⟩

theorem rootTwice (h : Well a) : nodeRoot (nodeRoot a) = nodeRoot a := by
  have finished := (root h).done
  generalize nodeRoot a = next at *
  simp [nodeRoot,finished]

theorem openedImage (h : Well a) (quiet : a.waiting = false) :
    view (fresh a.live (fun k => (a.cells k).trie)) = view a := by
  have image : (fun k => (a.cells k).trie) = book a.cells :=
    funext fun k => ((h.settled k).trans (h.quiet quiet k)).symm
  rw [image]
  cases live : a.live with
  | true => simp only [view,live]; rfl
  | false => simp only [view,live,h.missing live]; rfl

theorem commit (h : Well a) :
    Well (nodeCommit a) ∧ view (nodeCommit a) = view a := by
  have final := root h
  exact ⟨freshWell _ _,(openedImage final.well final.done).trans final.same⟩

theorem commitRead (source : Backend) (h : Well a) (k : Key) :
    get source (nodeCommit a) k = book a.cells k ∧
    getCommitted source (nodeCommit a) k = book a.cells k := by
  obtain ⟨well,same⟩ := commit h
  have result := readback source well k
  rw [same] at result
  exact result

theorem step (source : Backend) (h : Well a) (x : Step) :
    Well (nodeStep source a x) ∧ view (nodeStep source a x) = expectedStep (view a) x := by
  cases x with
  | tx tx => exact transaction source h tx
  | root => exact ⟨(root h).well,(root h).same⟩
  | commit => exact commit h

theorem history (source : Backend) (h : Well a) (xs : List Step) :
    Well (xs.foldl (nodeStep source) a) ∧
    view (xs.foldl (nodeStep source) a) = xs.foldl expectedStep (view a) := by
  induction xs generalizing a with
  | nil => exact ⟨h,rfl⟩
  | cons x xs ih =>
    obtain ⟨well,same⟩ := step source h x
    obtain ⟨g,v⟩ := ih well
    rw [same] at v
    exact ⟨g,v⟩

theorem everyRead (source read : Backend) (h : Well a) (xs : List Step) (k : Key) :
    let after := xs.foldl (nodeStep source) a
    let want := (xs.foldl expectedStep (view a)).values k
    get read after k = want ∧ getCommitted read after k = want ∧
    ((nodeRoot after).cells k).trie = want ∧
    get read (nodeCommit after) k = want ∧ getCommitted read (nodeCommit after) k = want := by
  obtain ⟨g,same⟩ := history source h xs
  rw [← same]
  exact ⟨(readback read g k).1,(readback read g k).2,(root g).image k,commitRead read g k⟩

theorem backendAgreement (left right : Backend) (h : Well a) (xs : List Step) :
    view (xs.foldl (nodeStep left) a) = view (xs.foldl (nodeStep right) a) :=
  (history left h xs).2.trans (history right h xs).2.symm

-- Inserting intermediate roots or successful commits can reset caches,
-- but preserves subsequent logical storage and account liveness.
theorem insertCommit (source : Backend) (h : Well a) (before after : List Step) :
    view ((before ++ [Step.root,Step.commit] ++ after).foldl (nodeStep source) a) =
    view ((before ++ after).foldl (nodeStep source) a) := by
  rw [(history source h _).2,(history source h _).2]
  simp [List.foldl_append,expectedStep]

end Ghost.StateFinal

#print axioms Ghost.StateFinal.rootLive
#print axioms Ghost.StateFinal.rootDeleted
#print axioms Ghost.StateFinal.root
#print axioms Ghost.StateFinal.rootTwice
#print axioms Ghost.StateFinal.openedImage
#print axioms Ghost.StateFinal.commit
#print axioms Ghost.StateFinal.commitRead
#print axioms Ghost.StateFinal.step
#print axioms Ghost.StateFinal.history
#print axioms Ghost.StateFinal.everyRead
#print axioms Ghost.StateFinal.backendAgreement
#print axioms Ghost.StateFinal.insertCommit
