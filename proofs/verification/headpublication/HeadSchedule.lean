import HeadMarkers

namespace Ghost.HeadPublication

def staged (b : Block) (c : Calls) : Prop :=
  (entries b).length ≤ c.putLimit.getD (entries b).length

def submitted (b : Block) (c : Calls) : Prop := staged b c ∧ c.index ≠ .deleteFailed

def accepted (b : Block) (c : Calls) : Prop := submitted b c ∧ c.batchFailed = false

theorem stageLimit (b : Block) (c : Calls) :
    staged b c ↔ ∀ n, c.putLimit = some n → b.transactions.length + 4 ≤ n := by
  cases h : c.putLimit <;> simp [staged, h, entryCount]

theorem earlyExit (b : Block) (c : Calls) (n : Nat)
    (limit : c.putLimit = some n) (fail : n < b.transactions.length + 4) :
    writeHeadBlock b c = ⟨.putFailed n, record ((entries b).take (n+1))⟩ := by
  simp [writeHeadBlock, limit, entryCount, fail]

theorem deleteExit (b : Block) (c : Calls) (ok : staged b c) (fail : c.index = .deleteFailed) :
    writeHeadBlock b c = ⟨.deleteFailed, record (entries b) ++ [.move b.head, .invalidate]⟩ := by
  simp [writeHeadBlock, Nat.not_lt.mpr ok, fail, prepare]

theorem batchExit (b : Block) (c : Calls) (ok : submitted b c) (fail : c.batchFailed = true) :
    writeHeadBlock b c = ⟨.batchFailed, prepare b c.index ++ [.submit]⟩ := by
  simp [writeHeadBlock, Nat.not_lt.mpr ok.1, ok.2, fail]

theorem acknowledgedOrder (b : Block) (c : Calls) (ok : accepted b c) :
    writeHeadBlock b c = ⟨.returned, prepare b c.index ++
      [.submit, .ack, .history b.head c.history, .header b.head, .hash b.head.hash,
       .headerGauge b.head.number, .snap b.head, .snapGauge b.head.number,
       .block b.head, .blockGauge b.head.number]⟩ := by
  simp [writeHeadBlock, Nat.not_lt.mpr ok.1.1, ok.1.2, ok.2, update]

theorem returnsIff (b : Block) (c : Calls) :
    (writeHeadBlock b c).exit = .returned ↔ accepted b c := by
  unfold writeHeadBlock accepted submitted staged
  dsimp only
  split <;> rename_i h
  · simp [Nat.not_le_of_lt h]
  · split <;> rename_i d
    · simp [d]
    · cases f : c.batchFailed <;> simp [Nat.le_of_not_lt h, d]

theorem submitIff (b : Block) (c : Calls) :
    .submit ∈ (writeHeadBlock b c).actions ↔ submitted b c := by
  unfold writeHeadBlock submitted staged
  dsimp only
  split <;> rename_i h
  · simp [record, -List.map_take, Nat.not_le_of_lt h]
  · split <;> rename_i d
    · simp [d, prepare, record]
    · split <;> simp [Nat.le_of_not_lt h, d, update]

theorem ackIff (b : Block) (c : Calls) :
    .ack ∈ (writeHeadBlock b c).actions ↔ accepted b c := by
  rw [← returnsIff]
  unfold writeHeadBlock
  dsimp only
  split
  · simp [record, -List.map_take]
  · split
    · simp [prepare, record, *]
    · split
      · cases h : c.index <;> simp [prepare, record]
      · simp [update]

theorem beforePromotion (m : Memory) (es : List Entry) :
    applyActions m (record es) = m := by
  suffices (es.map Action.put).foldl effect m = m from this
  induction es with
  | nil => rfl
  | cons e es ih => exact ih

theorem throughHistory (m : Memory) (b : Block) (c : Calls) :
    applyActions m (prepare b c.index ++ [.submit, .ack, .history b.head c.history]) = m := by
  have first := beforePromotion m (entries b)
  unfold applyActions at *
  cases c.index <;> simp [prepare, List.foldl_append, first, effect]

theorem noCacheStore (b : Block) (c : Calls) (m : Memory)
    (fatal : (writeHeadBlock b c).exit ≠ .returned) :
    applyActions m (writeHeadBlock b c).actions = m := by
  unfold writeHeadBlock at fatal ⊢
  dsimp only at fatal ⊢
  split
  · exact beforePromotion m _
  · have first := beforePromotion m (entries b)
    unfold applyActions at *
    split
    · simp [prepare, List.foldl_append, effect, *]
    · split
      · cases c.index <;> simp [prepare, List.foldl_append, first, effect]
      · simp [*] at fatal

-- These prefixes need not be observed by one reader. They describe where
-- each field changes in the writer's program order.
theorem cachePrefixes (m : Memory) (h : Head) (history : History) :
    let run := fun n => applyActions m ((update h history).take n)
    run 1 = m ∧ run 2 = {m with header := h} ∧
    run 3 = {m with header := h, hash := h.hash} ∧
    run 5 = {m with header := h, hash := h.hash, snap := h} ∧
    run 7 = promote m h := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem published (b : Block) (c : Calls) (m : Memory) (ok : accepted b c) :
    applyActions m (writeHeadBlock b c).actions = promote m b.head := by
  rw [acknowledgedOrder b c ok]
  have first := beforePromotion m (entries b)
  unfold applyActions at *
  cases c.index <;> simp [prepare, List.foldl_append, first, effect, promote]

theorem currentHeads (b : Block) (c : Calls) (m : Memory) (ok : accepted b c) :
    let next := applyActions m (writeHeadBlock b c).actions
    currentHeader next = b.head ∧ next.hash = b.head.hash ∧
    currentSnap next = b.head ∧ currentBlock next = b.head ∧
    currentSafe next = currentSafe m ∧ currentFinal next = currentFinal m := by
  simp [published b c m ok, currentHeader, currentSnap, currentBlock, currentSafe, currentFinal, promote]

theorem historyIndependent (b : Block) (c : Calls) (m : Memory) (a z : History) :
    applyActions m (writeHeadBlock b {c with history := a}).actions =
    applyActions m (writeHeadBlock b {c with history := z}).actions := by
  by_cases ok : accepted b c
  · rw [published b {c with history := a} m ok, published b {c with history := z} m ok]
  · have stop (h : History) : (writeHeadBlock b {c with history := h}).exit ≠ .returned :=
      mt (returnsIff b {c with history := h}).mp ok
    rw [noCacheStore _ _ m (stop a), noCacheStore _ _ m (stop z)]

#print axioms stageLimit
#print axioms earlyExit
#print axioms deleteExit
#print axioms batchExit
#print axioms acknowledgedOrder
#print axioms returnsIff
#print axioms submitIff
#print axioms ackIff
#print axioms beforePromotion
#print axioms throughHistory
#print axioms noCacheStore
#print axioms cachePrefixes
#print axioms published
#print axioms currentHeads
#print axioms historyIndependent

end Ghost.HeadPublication
