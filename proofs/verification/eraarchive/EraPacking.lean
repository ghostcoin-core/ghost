import EraLayout

namespace Ghost.EraArchive

def Proper (xs : Batch) :=
  xs ≠ [] ∧ xs.length ≤ blockCap ∧ (weight xs ≤ byteCap ∨ xs.length = 1)

def Ready (s : Plan) :=
  (∀ b ∈ s.emitted, Proper b) ∧ s.pending.length < blockCap ∧
  s.bytes = weight s.pending ∧ s.bytes < byteCap

theorem emptyReady : Ready {} := by
  simp [Ready, blockCap, byteCap, weight]

theorem drainForm (s : Plan) :
    (drain s).emitted = s.emitted ++ (if s.pending = [] then [] else [s.pending]) ∧
    (drain s).pending = [] := by
  cases s with
  | mk _ l _ => cases l <;> simp [drain]

theorem drainCount (s : Plan) (consistent : s.bytes = weight s.pending) :
    (drain s).bytes = 0 := by
  unfold drain
  split
  · simp_all [weight]
  · rfl

theorem drainExact (s : Plan) : material (drain s) = material s := by
  obtain ⟨emits, rest⟩ := drainForm s
  simp only [material, emits, rest]
  split <;> simp_all

theorem pendingProper (s : Plan) (h : Ready s) (ne : s.pending ≠ []) :
    Proper s.pending :=
  ⟨ne, Nat.le_of_lt h.2.1, Or.inl (h.2.2.1 ▸ Nat.le_of_lt h.2.2.2)⟩

theorem drainReady (s : Plan) (h : Ready s) : Ready (drain s) := by
  have a := (drainForm s).1
  have b := (drainForm s).2
  have c := drainCount s h.2.2.1
  refine ⟨?_, by simp [b, blockCap], by simp [b, c, weight], by simp [c, byteCap]⟩
  intro xs hx
  rw [a, List.mem_append] at hx
  rcases hx with left | right
  · exact h.1 xs left
  · split at right
    · simp at right
    · obtain rfl := List.mem_singleton.mp right
      exact pendingProper s h (by assumption)

theorem prepareReady (s : Plan) (e : Entry) (h : Ready s) : Ready (prepare s e) := by
  unfold prepare
  split
  · exact drainReady s h
  · exact h

theorem safeSum (s : Plan) (e : Entry) (h : Ready s) :
    (prepare s e).bytes + e.bytes ≤ byteCap ∨ (prepare s e).pending = [] := by
  have := h.2.2.2
  unfold prepare
  split
  · exact Or.inr (drainForm s).2
  · exact Or.inl (by omega)

theorem beforeOverflow (s : Plan) (e : Entry) (h : Ready s) (fits : e.bytes ≤ maxHeight) :
    (buffer (prepare s e) e).bytes ≤ maxHeight := by
  have good := prepareReady s e h
  rcases safeSum s e h with small | only
  · exact Nat.le_trans small (by decide : byteCap ≤ maxHeight)
  · have zero := good.2.2.1
    rw [only] at zero
    simpa [buffer, zero, weight]

theorem bufferedSize (t : Plan) (e : Entry) (h : t.bytes = weight t.pending) :
    (buffer t e).bytes = weight (buffer t e).pending := by
  simp [buffer, weight, h]

theorem bufferedProper (s : Plan) (e : Entry) (h : Ready s) :
    Proper (buffer (prepare s e) e).pending := by
  have good := prepareReady s e h
  refine ⟨by simp [buffer], ?_, ?_⟩
  · simp only [buffer, List.length_append, List.length_cons]
    exact good.2.1
  · rw [← bufferedSize _ _ good.2.2.1]
    rcases safeSum s e h with small | only
    · exact Or.inl small
    · exact Or.inr (by simp [buffer, only])

#print axioms emptyReady
#print axioms drainForm
#print axioms drainCount
#print axioms drainExact
#print axioms pendingProper
#print axioms drainReady
#print axioms prepareReady
#print axioms safeSum
#print axioms beforeOverflow
#print axioms bufferedSize
#print axioms bufferedProper

end Ghost.EraArchive
