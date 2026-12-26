import EraPacking

namespace Ghost.EraArchive

theorem afterDrain (t : Plan) (prev : ∀ b ∈ t.emitted, Proper b)
    (next : Proper t.pending) (bytes : t.bytes = weight t.pending) :
    Ready (drain t) := by
  obtain ⟨emits, rest⟩ := drainForm t
  rw [if_neg next.1] at emits
  have count := drainCount t bytes
  refine ⟨?_, by simp [rest, blockCap], by simp [rest, count, weight], by simp [count, byteCap]⟩
  intro xs hx
  rw [emits, List.mem_append, List.mem_singleton] at hx
  rcases hx with old | rfl
  · exact prev xs old
  · exact next

theorem putReady (s : Plan) (e : Entry) (h : Ready s) : Ready (put s e) := by
  have prev := prepareReady s e h
  have next := bufferedProper s e h
  have count := bufferedSize _ e prev.2.2.1
  unfold put
  dsimp only
  split
  · exact afterDrain _ prev.1 next count
  · have := next.2.1
    exact ⟨prev.1, by omega, count, by omega⟩

theorem putExact (s : Plan) (e : Entry) : material (put s e) = material s ++ [e] := by
  have prep : material (prepare s e) = material s := by
    unfold prepare
    split
    · exact drainExact s
    · rfl
  have pushed : material (buffer (prepare s e) e) = material s ++ [e] := by
    rw [← prep]
    simp [buffer, material]
  unfold put
  dsimp only
  split
  · exact (drainExact _).trans pushed
  · exact pushed

theorem packReady (s : Plan) (xs : Batch) (h : Ready s) : Ready (pack s xs) := by
  induction xs generalizing s with
  | nil => exact drainReady s h
  | cons e es ih => exact ih _ (putReady s e h)

theorem packExact (s : Plan) (xs : Batch) :
    (pack s xs).emitted.flatten = material s ++ xs ∧ (pack s xs).pending = [] := by
  induction xs generalizing s with
  | nil =>
    have de := drainExact s
    have empty := (drainForm s).2
    simp only [material, empty, List.append_nil] at de
    exact ⟨by simpa [pack, material] using de, empty⟩
  | cons e es ih =>
    simpa [pack, putExact] using ih (put s e)

theorem batchesProper (xs : Batch) : ∀ b ∈ batches xs, Proper b :=
  (packReady {} xs emptyReady).1

theorem batchesExact (xs : Batch) : (batches xs).flatten = xs := by
  simpa [material] using (packExact {} xs).1

theorem fileBoundaries (xss : List Batch) (b : Batch) (member : b ∈ files xss) :
    ∃ xs ∈ xss, b ∈ batches xs := List.mem_flatMap.mp member

theorem filesProper (xss : List Batch) : ∀ b ∈ files xss, Proper b := by
  intro b member
  obtain ⟨xs, _, h⟩ := fileBoundaries xss b member
  exact batchesProper xs b h

theorem filesExact (xss : List Batch) : (files xss).flatten = xss.flatten := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    change (batches xs ++ files rest).flatten = xs ++ rest.flatten
    simp [batchesExact, ih]

theorem oneOnly (xss : List Batch) (b : Batch) (h : b ∈ files xss) (over : weight b > byteCap) :
    b.length = 1 :=
  (filesProper xss b h).2.2.resolve_left (by omega)

theorem allPayloads (xss : List Batch) :
    ((files xss).map payload).flatten = (xss.flatten.map Entry.pair) := by
  rw [← filesExact xss]
  rw [List.map_flatten]
  rfl

#print axioms afterDrain
#print axioms putReady
#print axioms putExact
#print axioms packReady
#print axioms packExact
#print axioms batchesProper
#print axioms batchesExact
#print axioms fileBoundaries
#print axioms filesProper
#print axioms filesExact
#print axioms oneOnly
#print axioms allPayloads

end Ghost.EraArchive
