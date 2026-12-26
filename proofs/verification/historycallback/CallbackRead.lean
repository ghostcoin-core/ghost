import CallbackBudget

namespace Ghost.HistoryCallback
open Ghost.ReceiptFields
open Ghost.HistoryRecords

-- Account identities and topic hashes are opaque. Only comparisons
-- against the node's known constants affect the projected log shape.
structure Classifier where
  account : Nat → Account
  topic : Nat → Topic

def classify (c : Classifier) (p : Payload) : Header :=
  ⟨c.account p.emitter,(p.topics.head?.map c.topic).getD .other,p.topics.length,p.data.length⟩

def asInput (c : Classifier) (rows : List (List Payload)) : Input :=
  rows.map (fun logs => some (logs.map (fun p => some (classify c p))))

inductive Verdict where
  | missing
  | wrong (haveRows expected : Nat)
  | history (reply : Reply)
  deriving DecidableEq

inductive Access where
  | body
  | receipts
  deriving DecidableEq

structure Response where
  result : Verdict
  accesses : List Access
  deriving DecidableEq

abbrev Reader := Nat → Source → Option (List Raw)

def originalReader (bloom : Bloom) : Reader :=
  fun _ s => fields (ordinary bloom s)

def optimizedReader (bloom : Bloom) : Reader :=
  fun count s => fields (forHistory bloom count s).result

-- The body reader is unchanged. It must still decode the full body,
-- including transaction envelopes, uncles and optional withdrawals.
-- None means missing or malformed. Only a decoded count may be used.
def callback (reader : Reader) (g : Growth) (c : Classifier)
    (body : Option Nat) (s : Source) : Response :=
  match body with
  | none => ⟨.missing,[.body]⟩
  | some n =>
    if emptyBody n then ⟨.history (.records []),[.body]⟩
    else
      let rows := (reader n s).getD []
      let out := if mismatch rows.length n then Verdict.wrong rows.length n
        else .history (runAPI g (asInput c (rows.map Raw.logs)))
      ⟨out,[.body,.receipts]⟩

theorem sameRead (bloom : Bloom) (count : Nat) (s : Source) :
    optimizedReader bloom count s = readRaw s.framed ∧
    optimizedReader bloom count s = originalReader bloom count s := by
  obtain ⟨a,b⟩ := exactFields bloom count s
  exact ⟨a,a.trans b.symm⟩

theorem sameCallback (bloom : Bloom) (g : Growth) (c : Classifier)
    (body : Option Nat) (s : Source) :
    callback (optimizedReader bloom) g c body s =
    callback (originalReader bloom) g c body s := by
  have readers : optimizedReader bloom = originalReader bloom :=
    funext fun count => funext fun input => (sameRead bloom count input).2
  rw [readers]

theorem onlyBody (reader : Reader) (g : Growth) (c : Classifier) (s : Source) :
    callback reader g c none s = ⟨.missing,[.body]⟩ ∧
    callback reader g c (some 0) s = ⟨.history (.records []),[.body]⟩ := by
  exact ⟨rfl,rfl⟩

theorem oneReceiptRead (reader : Reader) (g : Growth) (c : Classifier) (s : Source)
    (n : Nat) (positive : 0 < n) :
    (callback reader g c (some n) s).accesses = [.body,.receipts] := by
  simp [callback,emptyBody,Nat.ne_of_gt positive]

theorem countFirst (bloom : Bloom) (g : Growth) (c : Classifier)
    (n : Nat) (s : Source) (positive : 0 < n)
    (different : ((readRaw s.framed).getD []).length ≠ n) :
    callback (optimizedReader bloom) g c (some n) s =
    ⟨.wrong ((readRaw s.framed).getD []).length n,[.body,.receipts]⟩ := by
  simp [callback,emptyBody,Nat.ne_of_gt positive,(sameRead bloom n s).1,mismatch,different]

theorem invalidStatus (bloom : Bloom) (g : Growth) (c : Classifier)
    (n bytes : Nat) (xs : List Stored) (positive : 0 < n)
    (invalid : ∃ x ∈ xs, ¬ validTag x.tag) :
    callback (optimizedReader bloom) g c (some n) ⟨bytes,some xs⟩ =
    ⟨.wrong 0 n,[.body,.receipts]⟩ := by
  have fail : unpack xs = none := by
    cases a : unpack xs with
    | none => rfl
    | some rs =>
      obtain ⟨x,mem,bad⟩ := invalid
      exact False.elim (bad ((unpackIff xs).mp (by simp [a]) x mem))
  have read : readRaw (some xs) = none := fail
  have goal := countFirst bloom g c n ⟨bytes,some xs⟩ positive
  simpa [read,Nat.ne_of_lt positive] using goal

theorem acceptedRows (bloom : Bloom) (g : Growth) (c : Classifier)
    (n bytes : Nat) (xs : List Stored) (positive : 0 < n) (count : xs.length = n)
    (allValid : ∀ x ∈ xs, validTag x.tag) :
    callback (optimizedReader bloom) g c (some n) ⟨bytes,some xs⟩ =
    ⟨.history (direct (events (asInput c (xs.map Stored.logs)))),[.body,.receipts]⟩ := by
  have valid := (unpackIff xs).mpr allValid
  cases ok : unpack xs with
  | none => simp [ok] at valid
  | some rows =>
    obtain ⟨_,_,logs,len⟩ := unpackOk ok
    have read : optimizedReader bloom n ⟨bytes,some xs⟩ = some rows :=
      (sameRead bloom n _).1.trans ok
    simp [callback,emptyBody,Nat.ne_of_gt positive,read,mismatch,len,count,logs,apiOrder]

theorem refuseLog (bloom : Bloom) (g : Growth) (c : Classifier)
    (n bytes : Nat) (xs : List Stored) (positive : 0 < n) (count : xs.length = n)
    (allValid : ∀ x ∈ xs, validTag x.tag) (pos : Fault)
    (earliest : direct (events (asInput c (xs.map Stored.logs))) = .failure pos) :
    callback (optimizedReader bloom) g c (some n) ⟨bytes,some xs⟩ =
    ⟨.history (.failure pos),[.body,.receipts]⟩ := by
  rw [acceptedRows _ _ _ _ _ _ positive count allValid,earliest]

theorem malformedBatch (bloom : Bloom) (g : Growth) (c : Classifier)
    (n bytes : Nat) (positive : 0 < n) :
    callback (optimizedReader bloom) g c (some n) ⟨bytes,none⟩ =
    ⟨.wrong 0 n,[.body,.receipts]⟩ := by
  exact countFirst bloom g c n ⟨bytes,none⟩ positive (Nat.ne_of_lt positive)

-- The callback returns copies in independently owned salt slots. No
-- pointer into the temporary group of stored receipts is required.
theorem returnedCopies (bloom : Bloom) (g : Growth) (c : Classifier)
    (n bytes : Nat) (xs : List Stored) (positive : 0 < n) (count : xs.length = n)
    (allValid : ∀ x ∈ xs, validTag x.tag)
    (out : List Output)
    (ok : callback (optimizedReader bloom) g c (some n) ⟨bytes,some xs⟩ =
      ⟨.history (.records out),[.body,.receipts]⟩)
    (build : Output → Request)
    (size : ∀ row ∈ out, (build row).input.length = row.source.header.size)
    (m : Memory) :
    let ws := writes HistoryRecords.initial (requests build out)
    (ws.map Prod.fst).Nodup ∧
    ws.map Prod.snd = (out.filter (·.part.salted)).map
      (fun row => (build row).input.drop (row.part.offset+row.part.width)) ∧
    ∀ i, (ws.foldl store m) (.wire i) = m (.wire i) := by
  rw [acceptedRows _ _ _ _ _ _ positive count allValid] at ok
  have done : runAPI g (asInput c (xs.map Stored.logs)) = .records out := by
    rw [apiOrder]
    exact Verdict.history.inj (congrArg Response.result ok)
  obtain ⟨different,values,_,wire⟩ := returnedSalts _ _ _ done build size m
  exact ⟨different,values,wire⟩

#print axioms malformedBatch
#print axioms returnedCopies

#print axioms sameRead
#print axioms sameCallback
#print axioms onlyBody
#print axioms oneReceiptRead
#print axioms countFirst
#print axioms invalidStatus
#print axioms acceptedRows
#print axioms refuseLog

end Ghost.HistoryCallback
