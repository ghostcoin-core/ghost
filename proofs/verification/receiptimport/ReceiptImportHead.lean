import ReceiptImportLayout

namespace Ghost.ReceiptImport

def canAdvance (c : Choice) (k : Key) :=
  c.lock = true ∧ k.number ≤ c.headerHeight ∧ c.failed = false ∧ c.selected = true

theorem closed (c : Choice) (k : Key) (h : c.lock = false) :
    updateHead c k = ⟨false, [.lock]⟩ := by
  simp [updateHead, h]

theorem rewound (c : Choice) (k : Key) (lock : c.lock = true) (h : c.headerHeight < k.number) :
    updateHead c k = ⟨false, [.lock, .compare c.headerHeight k, .unlock]⟩ := by
  simp [updateHead, lock, Nat.not_le_of_lt h]

theorem stayed (c : Choice) (k : Key) (lock : c.lock = true) (h : k.number ≤ c.headerHeight)
    (no : c.failed = true ∨ c.selected = false) :
    updateHead c k =
      ⟨false, [.lock, .compare c.headerHeight k, .choose c.snap k, .unlock]⟩ := by
  simp [updateHead, lock, h, no]

theorem advanced (c : Choice) (k : Key) (ok : canAdvance c k) :
    updateHead c k = ⟨true, [.lock, .compare c.headerHeight k, .choose c.snap k, .mark k.hash,
      .cache k, .gauge k.number, .unlock]⟩ := by
  obtain ⟨l, h, f, s⟩ := ok
  simp [updateHead, l, h, f, s]

theorem publishIff (c : Choice) (k : Key) :
    (updateHead c k).published = true ↔ canAdvance c k := by
  by_cases h : k.number ≤ c.headerHeight <;> cases l : c.lock <;> cases f : c.failed <;>
    cases s : c.selected <;> simp [updateHead, canAdvance, h, l, f, s]

theorem updateEffects (c : Choice) (k : Key) :
    let acts := (updateHead c k).actions
    published acts = (if (updateHead c k).published then [k] else []) ∧
    ignored acts = [] ∧ staged acts = [] ∧ committed acts = [] := by
  unfold updateHead
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · dsimp only
    split
    · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩

theorem snapshotOnly (c : Choice) (k : Key) :
    published (updateHead c k).actions = [k] ↔ canAdvance c k := by
  simp [(updateEffects c k).1, publishIff]

theorem released (c : Choice) (k : Key) (lock : c.lock = true) :
    (updateHead c k).actions.getLast? = some .unlock := by
  by_cases h : k.number ≤ c.headerHeight <;> cases f : c.failed <;> cases s : c.selected <;>
    simp [updateHead, lock, h, f, s]

#print axioms closed
#print axioms rewound
#print axioms stayed
#print axioms advanced
#print axioms publishIff
#print axioms updateEffects
#print axioms snapshotOnly
#print axioms released

end Ghost.ReceiptImport
