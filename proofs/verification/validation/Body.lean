import First
import ValidationLayout

namespace Ghost.Validation

def validateBody (b : Body) := first (bodyChecks b)

def noSidecars (ts : List Tx) := ∀ t ∈ ts, t.sidecar = false

theorem sidecarsIff (i : Nat) (ts : List Tx) : firstSidecar i ts = none ↔ noSidecars ts := by
  induction ts generalizing i with
  | nil => simp [firstSidecar, noSidecars]
  | cons x xs ih =>
    cases hx : x.sidecar <;> simp [firstSidecar, hx, ih, noSidecars]

theorem firstIndex (i index : Nat) (ts : List Tx) :
    firstSidecar i ts = some (.sidecar index) ↔
    ∃ before t after, ts = before ++ t :: after ∧ noSidecars before ∧
      t.sidecar = true ∧ index = i + before.length := by
  constructor
  · induction ts generalizing i with
    | nil => simp [firstSidecar]
    | cons x xs ih =>
      cases hx : x.sidecar with
      | true =>
        simp only [firstSidecar, hx, ↓reduceIte, Option.some.injEq, Fault.sidecar.injEq]
        rintro rfl
        exact ⟨[], x, xs, rfl, by simp [noSidecars], hx, rfl⟩
      | false =>
        simp only [firstSidecar, hx, Bool.false_eq_true, ↓reduceIte]
        intro h
        obtain ⟨before, t, after, eq, ok, hit, pos⟩ := (ih (i + 1)) h
        exact ⟨x :: before, t, after, by simp [eq], by simpa [noSidecars, hx] using ok,
          hit, by simp only [List.length_cons]; omega⟩
  · rintro ⟨before, t, after, rfl, ok, hit, rfl⟩
    induction before generalizing i with
    | nil => simp [firstSidecar, hit]
    | cons x xs ih =>
      have hx := ok x (by simp)
      have rest : noSidecars xs := fun y h => ok y (by simp [h])
      simp [firstSidecar, hx, ih (i + 1) rest]; omega

-- The concrete loop adds the current transaction's count before inspecting
-- its sidecar. Only a completed scan reaches the gas check.
def scan : Nat → Nat → List Tx → Option Fault × Nat
  | _, n, [] => (none, n)
  | i, n, t :: ts =>
    let next := (n + t.blobs) % 2^64
    if t.sidecar then (some (.sidecar i), next) else scan (i + 1) next ts

theorem scanStops (i n : Nat) (ts : List Tx) : (scan i n ts).1 = firstSidecar i ts := by
  induction ts generalizing i n with
  | nil => rfl
  | cons x xs ih => cases hx : x.sidecar <;> simp [scan, firstSidecar, hx, ih]

theorem scanCounts (i n : Nat) (ts : List Tx) (hn : n < 2^64) (ok : noSidecars ts) :
    (scan i n ts).2 = (n + blobCount ts) % 2^64 := by
  induction ts generalizing i n with
  | nil => simpa [scan, blobCount] using (Nat.mod_eq_of_lt hn).symm
  | cons x xs ih =>
    have rest : noSidecars xs := fun y h => ok y (by simp [h])
    simp only [scan, ok x (by simp), Bool.false_eq_true, ↓reduceIte]
    rw [ih _ _ (Nat.mod_lt _ (by decide)) rest, Nat.mod_add_mod]
    simp [blobCount, Nat.add_assoc]

theorem withdrawalsIff (b : Body) :
    withdrawals b = none ↔ b.withdrawalsHash = b.withdrawalRoot := by
  cases x : b.withdrawalsHash <;> cases y : b.withdrawalRoot <;> simp [withdrawals, x, y, compareIff]

-- The node tests an integer quotient, not a remainder. A nil gas field uses
-- the signed comparison. This specification includes all 64-bit wrap cases.
def gasAgrees (word : Nat) : Option Nat → Prop
  | some gas => word * 131072 ≤ gas ∧ gas < (word + 1) * 131072
  | none => word = 0 ∨ 2^63 ≤ word

theorem gasIff (b : Body) :
    blobCheck gasPerBlob b = none ↔ gasAgrees (countWord b.txs) b.blobGas := by
  cases h : b.blobGas <;> simp [blobCheck, gasAgrees, h, issueIff, gasPerBlob] <;> omega

theorem ancestorIff (b : Body) : ancestor b = none ↔ b.parentState = true := by
  cases s : b.parentState <;> cases p : b.parentBlock <;> simp [ancestor, s, p]

theorem ancestorRefusal (b : Body) (e : Fault) :
    ancestor b = some e ↔ b.parentState = false ∧
      e = (if b.parentBlock then .prunedAncestor else .unknownAncestor) := by
  cases s : b.parentState <;> cases p : b.parentBlock <;> simp [ancestor, s, p, eq_comm]

def bodyValid (b : Body) : Prop :=
  b.known = false ∧ b.engineReject = false ∧ b.uncleHash.1 = b.uncleHash.2 ∧
  b.txHash.1 = b.txHash.2 ∧ b.withdrawalsHash = b.withdrawalRoot ∧
  noSidecars b.txs ∧ gasAgrees (countWord b.txs) b.blobGas ∧ b.parentState = true

theorem bodyIff (b : Body) : validateBody b = none ↔ bodyValid b := by
  simp only [validateBody, firstClear, bodyChecks, clearAppend, clearOne, issueIff,
    compareIff, withdrawalsIff, sidecarsIff, gasIff, ancestorIff, bodyValid, and_assoc]

theorem bodyRejectedIff (b : Body) (e : Fault) :
    validateBody b = some e ↔ earliest
      [issue b.known .known, issue b.engineReject .uncles,
       compareValues b.uncleHash .uncleHash, compareValues b.txHash .txHash,
       withdrawals b, firstSidecar 0 b.txs, blobCheck gasPerBlob b, ancestor b] e :=
  firstRejected (bodyChecks b) e

theorem countZero (ts : List Tx) : blobCount ts = 0 ↔ ∀ t ∈ ts, t.blobs = 0 := by
  induction ts with
  | nil => simp [blobCount]
  | cons x xs ih => simp [blobCount, ← ih]

theorem randomXBodyIff (b : Body) (uncles : Nat) (engine : b.engineReject = randomXUncles uncles)
    (header : supportedBodyFields b) (fits : blobCount b.txs < 2^63) :
    validateBody b = none ↔ b.known = false ∧ uncles = 0 ∧
      b.uncleHash.1 = b.uncleHash.2 ∧ b.txHash.1 = b.txHash.2 ∧ b.withdrawalRoot = none ∧
      noSidecars b.txs ∧ (∀ t ∈ b.txs, t.blobs = 0) ∧ b.parentState = true := by
  have bound : blobCount b.txs < 2^64 := by omega
  simp [bodyIff, bodyValid, engine, randomXUncles, header.1, header.2, countWord, gasAgrees,
    Nat.mod_eq_of_lt bound, Nat.not_le.mpr fits, countZero, eq_comm (a := none) (b := b.withdrawalRoot)]

theorem withdrawalsRejected (b : Body) (e : Fault) :
    withdrawals b = some e ↔
      (b.withdrawalsHash ≠ none ∧ b.withdrawalRoot = none ∧ e = .missingWithdrawals) ∨
      (b.withdrawalsHash ≠ none ∧ b.withdrawalRoot ≠ none ∧
       b.withdrawalsHash ≠ b.withdrawalRoot ∧ e = .withdrawalsHash) ∨
      (b.withdrawalsHash = none ∧ b.withdrawalRoot ≠ none ∧ e = .extraWithdrawals) := by
  cases x : b.withdrawalsHash <;> cases y : b.withdrawalRoot <;>
    simp [withdrawals, x, y, comparisonRejected, eq_comm (b := e)]

theorem gasRejected (b : Body) (e : Fault) :
    blobCheck gasPerBlob b = some e ↔
      ¬ gasAgrees (countWord b.txs) b.blobGas ∧
        e = (if b.blobGas.isSome then .blobGas else .unexpectedBlobs) := by
  rw [← gasIff]
  cases x : b.blobGas <;> simp [blobCheck, x, issueRejected, issueIff]

#print axioms sidecarsIff
#print axioms firstIndex
#print axioms scanStops
#print axioms scanCounts
#print axioms withdrawalsIff
#print axioms gasIff
#print axioms ancestorIff
#print axioms ancestorRefusal
#print axioms bodyIff
#print axioms bodyRejectedIff
#print axioms countZero
#print axioms randomXBodyIff
#print axioms withdrawalsRejected
#print axioms gasRejected

end Ghost.Validation
