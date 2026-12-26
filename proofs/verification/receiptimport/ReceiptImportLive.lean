import ReceiptImportBatch

namespace Ghost.ReceiptImport

def leading (skip : Bool) (xs : List Pair) :=
  if skip then [] else xs.takeWhile (fun p => p.1.access.known)

def todo (skip : Bool) (xs : List Pair) :=
  if skip then xs else xs.dropWhile (fun p => p.1.access.known)

def origin (i : Nat) (xs : List Pair) (index : Nat) (err : Option Fault) : Prop :=
  index = 0 ∨ ∃ prior p rest, xs = prior ++ p :: rest ∧ index = i + prior.length ∧
    p.1.access.header = false ∧ err = some (.missing p.1.key)

theorem carryOrigin (p : Pair) (ps : List Pair) (i index : Nat) (err : Option Fault)
    (h : origin (i+1) ps index err) : origin i (p :: ps) index err := by
  rcases h with h | ⟨prev, q, rest, rfl, pos, unknown, e⟩
  · exact .inl h
  · exact .inr ⟨p :: prev, q, rest, rfl, by simp; omega, unknown, e⟩

structure Facts (c : Live) (tip : Key) (i : Nat) (skip : Bool) (b : Buffer)
    (xs : List Pair) (v : Report) : Prop where
  ignoredPrefix : v.skipped <+: leading skip xs
  stagedPrefix : v.pairs <+: todo skip xs
  bodyOrder : v.bodies = v.pairs.map (fun p => p.1.key)
  ackPrefix : v.ack <+: b.pairs ++ v.pairs
  index : origin i xs v.index v.error
  heads : v.heads = if v.error = none then published (updateHead c.choice tip).actions else []
  complete : v.error = none → v.skipped = leading skip xs ∧
    v.pairs = todo skip xs ∧ v.ack = b.pairs ++ v.pairs

theorem halted (c : Live) (tip : Key) (i : Nat) (skip : Bool) (b : Buffer)
    (xs : List Pair) (e : Fault) (idx : Nat) (originOK : origin i xs idx (some e)) :
    Facts c tip i skip b xs {error := some e, index := idx} := by
  constructor <;> simp [originOK]

theorem finished (c : Live) (tip : Key) (i : Nat) (skip : Bool) (b : Buffer)
    (positive : b.bytes = 0 → b.pairs = []) :
    Facts c tip i skip b [] (report (finish c tip b)) := by
  by_cases sent : b.bytes > 0 → c.lastError = none
  · rw [doneReport c tip b positive sent]
    constructor <;> simp [origin, leading, todo]
  · simp only [not_imp] at sent
    obtain ⟨e, err⟩ := Option.ne_none_iff_exists'.mp sent.2
    rw [finalFailure _ _ _ sent.1 e err]
    exact halted _ _ _ _ _ _ e 0 (.inl rfl)

theorem skippedOne (c : Live) (tip : Key) (i : Nat) (b : Buffer) (p : Pair)
    (ps : List Pair) (v : Report) (known : p.1.access.known = true)
    (tail : Facts c tip (i+1) false b ps v) :
    Facts c tip i false b (p :: ps) {v with skipped := p :: v.skipped} := by
  refine ⟨?_, ?_, tail.bodyOrder, tail.ackPrefix, carryOrigin _ _ _ _ _ tail.index, tail.heads, ?_⟩
  · simpa [leading, List.takeWhile_cons, known] using tail.ignoredPrefix
  · simpa [todo, List.dropWhile_cons, known] using tail.stagedPrefix
  · intro ok
    simpa [leading, todo, List.takeWhile_cons, List.dropWhile_cons, known] using tail.complete ok

theorem nowActive (skip : Bool) (p : Pair) (ps : List Pair)
    (active : ¬(!skip && p.1.access.known) = true) :
    leading skip (p :: ps) = [] ∧ todo skip (p :: ps) = p :: ps := by
  cases skip <;> simp [leading, todo, List.takeWhile_cons, List.dropWhile_cons] at active ⊢
  simp [active]

theorem stoppedBatch (c : Live) (tip : Key) (i : Nat) (skip : Bool) (b : Buffer)
    (p : Pair) (ps : List Pair) (e : Fault) (active : ¬(!skip && p.1.access.known) = true) :
    Facts c tip i skip b (p :: ps) {error := some e, bodies := [p.1.key], pairs := [p]} := by
  have shape := nowActive skip p ps active
  constructor <;> simp [shape, origin]

theorem extended (c : Live) (tip : Key) (i : Nat) (skip : Bool) (b : Buffer)
    (p : Pair) (ps : List Pair) (v : Report) (active : ¬(!skip && p.1.access.known) = true)
    (tail : Facts c tip (i+1) true (nextBuffer (add b p)) ps v) :
    Facts c tip i skip b (p :: ps) (prependReport (add b p) p v) := by
  obtain ⟨nil, rest⟩ := nowActive skip p ps active
  refine ⟨?_, ?_, ?_, ?_, carryOrigin _ _ _ _ _ tail.index, tail.heads, ?_⟩
  · rw [nil]
    simpa [prependReport, leading] using tail.ignoredPrefix
  · rw [rest]
    simpa [prependReport, todo] using tail.stagedPrefix
  · simp [prependReport, tail.bodyOrder]
  · obtain ⟨suffix, eq⟩ := tail.ackPrefix
    refine ⟨suffix, ?_⟩
    cases h : full (add b p) with
    | false =>
      simp only [nextBuffer, h, Bool.false_eq_true, ↓reduceIte] at eq
      simp only [add] at h
      simpa [prependReport, h, add] using eq
    | true =>
      simp [nextBuffer, h] at eq
      simp only [add] at h
      simp [prependReport, h, add, eq]
  · intro ok
    obtain ⟨a, x, d⟩ := tail.complete ok
    cases h : full (add b p) <;>
      simp [leading, todo, nextBuffer, h] at a x d <;>
      simp only [add] at h d <;>
      simp [prependReport, h, add, a, x, d, nil, rest]

theorem allLive (c : Live) (tip : Key) (i : Nat) (skip : Bool) (b : Buffer)
    (xs : List Pair) (positive : b.bytes = 0 → b.pairs = [])
    (sizes : ∀ p ∈ xs, 0 < p.1.access.bytes) :
    Facts c tip i skip b xs (report (liveLoop c tip i skip b xs)) := by
  induction xs generalizing i skip b with
  | nil => exact finished c tip i skip b positive
  | cons p ps ih =>
    obtain ⟨bytes, tailSizes⟩ := List.forall_mem_cons.mp sizes
    rw [liveLoop]
    split
    · exact halted _ _ _ _ _ _ .interrupted 0 (.inl rfl)
    split
    · rename_i no
      exact halted _ _ _ _ _ _ (.missing p.1.key) i
        (.inr ⟨[], p, ps, rfl, rfl, by simpa using no, rfl⟩)
    split
    · rename_i known
      simp at known
      rcases known with ⟨rfl, h⟩
      rw [skippedReport]
      exact skippedOne _ _ _ _ _ _ _ h (ih _ _ _ positive tailSizes)
    · rename_i active
      by_cases ok : full (add b p) = true → p.1.access.flushError = none
      · have ready : (nextBuffer (add b p)).bytes = 0 → (nextBuffer (add b p)).pairs = [] := by
          rw [resetAt]
          split
          · simp
          · dsimp only
            omega
        rw [stageReport _ _ _ _ ok]
        exact extended _ _ _ _ _ _ _ _ active (ih _ _ _ ready tailSizes)
      · simp only [not_imp] at ok
        obtain ⟨e, err⟩ := Option.ne_none_iff_exists'.mp ok.2
        rw [failedReport _ _ _ _ ok.1 e err]
        exact stoppedBatch _ _ _ _ _ _ _ _ active

#print axioms carryOrigin
#print axioms halted
#print axioms finished
#print axioms skippedOne
#print axioms nowActive
#print axioms stoppedBatch
#print axioms extended
#print axioms allLive

end Ghost.ReceiptImport
