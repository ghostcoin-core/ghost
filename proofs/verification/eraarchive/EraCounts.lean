import EraSchedule

namespace Ghost.EraArchive

-- A uniform sufficient bound lets us count flushes without assuming that
-- different records have the same size. Actual syncs require successful IO.
def Light (s : Plan) :=
  s.pending.length < blockCap ∧ s.bytes ≤ 65535 * s.pending.length

def progress (s : Plan) := blockCap * s.emitted.length + s.pending.length

theorem lightBuffer (s : Plan) (e : Entry) (h : Light s) (small : e.bytes ≤ 65535) :
    prepare s e = s ∧ (buffer s e).bytes < byteCap := by
  unfold Light blockCap at h
  have less : s.bytes + e.bytes < byteCap := by unfold byteCap; omega
  exact ⟨if_neg (by omega), less⟩

theorem countStep (s : Plan) (e : Entry) (h : Light s) (small : e.bytes ≤ 65535) :
    Light (put s e) ∧ progress (put s e) = progress s + 1 := by
  have ⟨same, below⟩ := lightBuffer s e h small
  have keep : ¬ (buffer s e).bytes ≥ byteCap := by omega
  have pushed : (buffer s e).pending.isEmpty = false := by simp [buffer]
  simp only [put, same, keep, or_false]
  unfold Light blockCap at h
  split
  · simp [Light, progress, drain, pushed, blockCap]
    simp only [buffer, List.length_append, List.length_cons, List.length_nil, blockCap] at *
    omega
  · simp only [Light, progress, buffer, List.length_append, List.length_cons,
      List.length_nil, blockCap] at *
    omega

theorem tailCount (s : Plan) (h : Light s) :
    (drain s).emitted.length = (progress s + 127) / 128 := by
  unfold Light blockCap at h
  simp only [progress, blockCap, (drainForm s).1, List.length_append]
  split
  next empty => simp only [empty, List.length_nil]; omega
  next nonempty =>
    have := List.length_pos_iff.mpr nonempty
    simp only [List.length_cons, List.length_nil]
    omega

theorem packCount (s : Plan) (xs : Batch) (h : Light s) (small : ∀ e ∈ xs, e.bytes ≤ 65535) :
    (pack s xs).emitted.length = (progress s + xs.length + 127) / 128 := by
  induction xs generalizing s with
  | nil => exact tailCount s h
  | cons e es ih =>
    obtain ⟨he, hs⟩ := List.forall_mem_cons.mp small
    have ⟨ready, step⟩ := countStep s e h he
    rw [pack, ih _ ready hs, step, List.length_cons]
    omega

theorem batchCount (xs : Batch) (small : ∀ e ∈ xs, e.bytes ≤ 65535) :
    (batches xs).length = (xs.length + 127) / 128 := by
  simpa [progress] using packCount {} xs (by simp [Light, blockCap]) small

theorem fileCount (xss : List Batch) (small : ∀ xs ∈ xss, ∀ e ∈ xs, e.bytes ≤ 65535) :
    (files xss).length = (xss.map (fun xs => (xs.length + 127) / 128)).sum := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    obtain ⟨now, later⟩ := List.forall_mem_cons.mp small
    change (batches xs ++ files rest).length = _
    rw [List.length_append, batchCount _ now, ih later, List.map_cons, List.sum_cons]

#print axioms lightBuffer
#print axioms countStep
#print axioms tailCount
#print axioms packCount
#print axioms batchCount
#print axioms fileCount

end Ghost.EraArchive
