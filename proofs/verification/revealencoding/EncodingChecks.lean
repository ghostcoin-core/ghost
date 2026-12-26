import ExtractedEncoding

namespace Ghost.RevealEncoding

theorem fixedLayout :
    capacity = 1638400 ∧ depth = 2 ∧ proofStart = 191 ∧ noteStart = proofStart + capacity ∧
    coinSize = noteStart + 380 + 16 ∧ dataSize = noteStart + 156 ∧
    purposeCode .reveal = 1 ∧ purposeCode .revoke = 2 := by decide

theorem passed (a : Option Fault) (rest : List (Option Fault)) :
    first (a :: rest) = none ↔ a = none ∧ first rest = none := by
  cases a <;> simp [first]

theorem firstFailure (checks : List (Option Fault)) (e : Fault) :
    first checks = some e ↔
    ∃ n rest, checks = List.replicate n none ++ (some e :: rest) := by
  constructor
  · induction checks with
    | nil => simp [first]
    | cons head tail ih =>
      cases head with
      | none =>
        intro h
        obtain ⟨n, rest, hrest⟩ := ih h
        exact ⟨n+1,rest,by rw [List.replicate_succ, List.cons_append, hrest]⟩
      | some a =>
        intro h
        exact ⟨0,tail,by simp [show a = e from Option.some.inj h]⟩
  · rintro ⟨n,rest,rfl⟩
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.cons_append,first,ih]

theorem stopPass (test : Bool) (e : Fault) : stop test e = none ↔ test = false := by
  cases test <;> simp [stop]

theorem coinRecovery (x : Coin) :
    x.recover = none ↔ x.now.tip = x.recordTip ∧ x.chain = x.recordChain ∧
      ∃ r, x.status = .settled r := by
  unfold Coin.recover
  split
  · simp_all
    grind
  · cases h : x.status <;> simp_all

theorem dataRecovery (x : Data) :
    x.recover = none ↔ x.now.tip = x.recordTip ∧ x.spent = false := by
  by_cases h : x.now.tip = x.recordTip <;> simp [Data.recover,h,stopPass]

theorem depthIff (tip proof : Nat) :
    missingOr (checkedSub tip depth) (fun h => decide (h < proof)) = false ↔
      proof + 2 ≤ tip := by
  unfold checkedSub depth
  split <;> simp [missingOr] <;> omega

theorem checkedRoot (found : Option Bytes) (root : Bytes) :
    missingOr found (fun r => r != root) = false ↔ found = some root := by
  cases found <;> simp [missingOr]

def Coin.Reusable (x : Coin) : Prop :=
  x.status.root = x.root ∨
  (x.height + 2 ≤ x.now.height ∧ x.now.roots x.height = some x.root)

theorem rootReuse (x : Coin) :
    (if x.status.root != x.root then
      stop (missingOr (checkedSub x.now.height depth) (fun h => decide (h < x.height)) ||
        missingOr (x.now.roots x.height) (fun r => r != x.root)) .recordMismatch
     else none) = none ↔ x.Reusable := by
  by_cases h : x.status.root = x.root <;>
    simp [Coin.Reusable,h,stopPass,depthIff,checkedRoot]

-- The matched input before reading an older header or asking for a price.
def Coin.Matched (x : Coin) :=
  x.now.tip.network = x.network ∧ x.now.tip = x.recordTip ∧ x.chain = x.recordChain ∧
  (∃ r, x.status = .settled r) ∧ x.commitment = x.recordCommitment ∧
  x.tree = x.recordTree ∧ x.position = x.recordPosition ∧ x.marker = x.recordMarker ∧
  x.fee = feeWord x.approved

def Data.Matched (x : Data) :=
  x.now.tip = x.recordTip ∧ x.spent = false ∧ x.network = x.now.tip.network ∧
  x.chain = x.recordChain ∧ x.root = x.recordRoot ∧ x.marker = x.recordMarker ∧ x.cf = x.recordCF

-- The price class, requested amount and entire public word are separate checks.
def Coin.Authorized (x : Coin) (size : Nat) : Prop :=
  x.Matched ∧ x.Reusable ∧ (∃ a, x.now.quote .coin x.approved.val = .ok a) ∧ size ≤ 1638400

def Data.Authorized (x : Data) (size : Nat) : Prop :=
  x.Matched ∧ (∃ a, x.now.quote .data (x.fee.drop 16) = .ok a ∧ feeWord a = x.fee) ∧ size ≤ 1638400

theorem coinChecks (x : Coin) (size : Nat) :
    first (x.checks size) = none ↔ x.Authorized size := by
  simp only [Coin.checks,passed,coinRecovery,rootReuse,stopPass]
  cases h : x.now.quote .coin x.approved.val <;> simp [first,Coin.Authorized,Coin.Matched,capacity,and_assoc,h]

theorem dataChecks (x : Data) (size : Nat) :
    first (x.checks size) = none ↔ x.Authorized size := by
  simp only [Data.checks,passed,dataRecovery,stopPass]
  cases h : x.now.quote .data (x.fee.drop 16) <;> simp [first,Data.Authorized,Data.Matched,capacity,and_assoc,h,stopPass]

theorem wholeFee (a : Amount) :
    (feeWord a).length = 32 ∧ (feeWord a).take 16 = List.replicate 16 0 ∧
    (feeWord a).drop 16 = a.val := by
  have h := a.property
  simp [feeWord,h]

theorem dataUpperZero {x : Data} {n : Nat} (ok : x.Authorized n) :
    x.fee.take 16 = List.replicate 16 0 ∧
    ∃ a, x.now.quote .data (x.fee.drop 16) = .ok a ∧ a.val = x.fee.drop 16 := by
  obtain ⟨_,⟨a,quote,eq⟩,_⟩ := ok
  exact ⟨eq ▸ (wholeFee a).2.1,a,quote,by rw [← eq,(wholeFee a).2.2]⟩

theorem coinUpperZero {x : Coin} {n : Nat} (ok : x.Authorized n) :
    x.fee.take 16 = List.replicate 16 0 ∧ x.fee.drop 16 = x.approved.val := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,eq⟩,_⟩ := ok
  rw [eq]
  exact (wholeFee x.approved).2

theorem differentCoinRoot {x : Coin} {n : Nat} (ok : x.Authorized n)
    (changed : x.status.root ≠ x.root) :
    x.height + 2 ≤ x.now.height ∧ x.now.roots x.height = some x.root := by
  obtain ⟨_,reuse,_⟩ := ok
  exact Or.resolve_left reuse changed

theorem differentDataRoot {x : Data} (n : Nat) (changed : x.root ≠ x.recordRoot) :
    first (x.checks n) ≠ none := by
  rw [Ne, dataChecks]
  exact fun ok => changed ok.1.2.2.2.2.1

#print axioms fixedLayout
#print axioms passed
#print axioms firstFailure
#print axioms stopPass
#print axioms coinRecovery
#print axioms dataRecovery
#print axioms depthIff
#print axioms checkedRoot
#print axioms rootReuse
#print axioms coinChecks
#print axioms dataChecks
#print axioms wholeFee
#print axioms dataUpperZero
#print axioms coinUpperZero
#print axioms differentCoinRoot
#print axioms differentDataRoot

end Ghost.RevealEncoding
