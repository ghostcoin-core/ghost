import HistoryRecordLayout

namespace Ghost.HistoryRecords

def expected (h : Header) : List Kind :=
  match h.account with
  | .coin => if h.topics = 2 then [.coin,.coinMarkers] else [.coin]
  | .data => if h.topics = 2 then [.dataMarkers] else [.data]
  | .other => []

def fieldBounds (h : Header) (p : Part) :=
  p.width ≤ noteSize ∧ p.offset + p.width ≤ h.size ∧
  (p.salted = true → p.offset + p.width + saltSize = h.size) ∧
  (p.width = 0 → h.topics = 2)

theorem weightBound (h : Header) :
    weight h ≤ 2 ∧ (weight h = 0 ↔ ignored h = true) := by
  rcases h with ⟨account,topic,tags,size⟩
  cases account <;> simp [weight,ignored]
  split <;> decide

-- Counted space, ordered output kinds and bounds for all nine forms,
-- including zero extension of the two short note formats.
theorem shape (h : Header) (parts : List Part) (ok : route h = some parts) :
    parts.length = weight h ∧ parts.map Part.kind = expected h ∧
    ∀ p ∈ parts, fieldBounds h p := by
  rcases h with ⟨account,topic,tags,size⟩
  cases account <;> cases topic <;> simp [route,ignored] at ok
  all_goals repeat' split at ok
  all_goals simp_all [weight,expected,fieldBounds,noteSize,saltSize]
  all_goals first | subst parts | obtain ⟨_,rfl⟩ := ok
  all_goals simp

theorem ignoredOutput (h : Header) (skip : ignored h = true) : route h = some [] := by
  simp [route,skip]

theorem visibleOutput (h : Header) (parts : List Part)
    (ok : route h = some parts) (keep : ignored h = false) :
    0 < parts.length ∧ parts.length ≤ 2 := by
  rw [(shape h parts ok).1]
  have bound := weightBound h
  simp [keep] at bound
  omega

#print axioms weightBound
#print axioms shape
#print axioms ignoredOutput
#print axioms visibleOutput

end Ghost.HistoryRecords
