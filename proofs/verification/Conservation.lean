import FieldLaw
import RevealEquations

/- Arithmetic projection of the ordinary v2 coin trace.

   The Rust test checks the exact assertions, gates, row numbers and column
   numbers behind the premises below. Field elements are represented by
   their canonical natural numbers. No premise bounds either private amount
   or the carries by the ranges we are trying to prove. -/

namespace Ghost

abbrev Word := Nat → Nat
abbrev Trace := Nat → Nat → Nat

def bit (x : Nat) : Prop := (x * (x + (modulus - 1))) % modulus = 0

-- A private amount starts at byte 59 of the input block. The bit index
-- within a byte is little endian. The amount itself is big endian.
def octet (s : Word) : Nat :=
  s 0 + 2 * (s 1 + 2 * (s 2 + 2 * (s 3 + 2 * (s 4 + 2 * (s 5 + 2 * (s 6 + 2 * s 7))))))

def hidden (t : Trace) (row i : Nat) : Nat :=
  octet (fun k => t row (3105 + 8 * i + k))

def published (p : Word) (offset i : Nat) : Nat := p (offset + i)

def pair (w : Word) (j : Nat) : Nat :=
  w (30 - 2 * j) * 256 + w (31 - 2 * j)

-- Read all 32 bytes, including the high bytes.
def readBE (w : Word) : Nat → Nat
  | 0 => 0
  | n + 1 => readBE w n * 256 + w n

def amount (w : Word) := readBE w 32

structure PrivateRow (t : Trace) (row base : Nat) : Prop where
  bits : ∀ i < 32, ∀ k < 8, bit (t row (3105 + 8 * i + k))
  high : ∀ i < 20, hidden t row i % modulus = 0
  tie : ∀ j < 6, pair (hidden t row) j % modulus = t row (base + j) % modulus

structure Satisfies (p : Word) (t : Trace) : Prop where
  bytes : ∀ i < 655, p i < 256
  canonical : ∀ r < 2048, ∀ c < 3890, t r c < modulus
  input : PrivateRow t 120 3802
  rest : PrivateRow t 984 3808
  stable : ∀ r < 2047, ∀ c, 3802 ≤ c → c < 3814 → t (r + 1) c = t r c
  outHigh : ∀ i < 20, p (163 + i) = 0
  feeHigh : ∀ i < 20, p (195 + i) = 0
  carryBits : ∀ i < 10, bit (t 0 (3814 + i))
  exclusive : ∀ i < 5, (t 0 (3814 + 2 * i) * t 0 (3815 + 2 * i)) % modulus = 0
  rows : Equations p (t 0)

private theorem asBit {x : Nat} (lt : x < modulus) (h : bit x) : x ≤ 1 := by
  have hz := zeroProduct h
  unfold modulus at *
  omega

private theorem octetBound {s : Word} (h : ∀ k < 8, s k ≤ 1) : octet s < 256 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  unfold octet
  omega

private def encoded (w : Word) : Prop := (∀ i < 20, w i = 0) ∧ (∀ i < 32, w i < 256)

private theorem pairBound {w : Word} (ok : encoded w) {j : Nat} (hj : j < 6) :
    pair w j < 65536 := by
  have hi := ok.2 (30 - 2 * j) (by omega)
  have lo := ok.2 (31 - 2 * j) (by omega)
  unfold pair
  omega

private theorem packEq {w : Word} (ok : encoded w) :
    amount w = pair w 0 + 65536 * (pair w 1 + 65536 * (pair w 2 +
      65536 * (pair w 3 + 65536 * (pair w 4 + 65536 * pair w 5)))) := by
  have zero : ∀ n ≤ 20, readBE w n = 0 := by
    intro n hl
    induction n with
    | zero => rfl
    | succ n ih => rw [readBE, ih (by omega), ok.1 n (by omega)]
  have hh := zero 20 (by decide)
  simp [amount, readBE, pair] at hh ⊢
  omega

private theorem amountBound {w : Word} (ok : encoded w) : amount w < 2^96 := by
  have h0 := pairBound ok (j := 0) (by decide)
  have h1 := pairBound ok (j := 1) (by decide)
  have h2 := pairBound ok (j := 2) (by decide)
  have h3 := pairBound ok (j := 3) (by decide)
  have h4 := pairBound ok (j := 4) (by decide)
  have h5 := pairBound ok (j := 5) (by decide)
  rw [packEq ok]
  omega

variable {p : Word} {t : Trace}

private theorem decode (h : Satisfies p t) {r b : Nat}
    (rt : r < 2048) (lb : 3802 ≤ b) (ub : b ≤ 3808) (a : PrivateRow t r b) :
    encoded (hidden t r) ∧ ∀ j < 6, t 0 (b + j) = pair (hidden t r) j := by
  have valid : ∀ i < 32, hidden t r i < 256 := by
    intro i hi
    apply octetBound
    intro k hk
    exact asBit (h.canonical r rt _ (by omega)) (a.bits i hi k hk)
  have ok : encoded (hidden t r) := by
    refine ⟨?_, valid⟩
    intro i hi
    have small := valid i (by omega)
    have zero := a.high i hi
    rwa [Nat.mod_eq_of_lt (show hidden t r i < modulus by unfold modulus; omega)] at zero
  refine ⟨ok, ?_⟩
  intro j hj
  have eq := a.tie j hj
  have lt := pairBound ok hj
  rw [Nat.mod_eq_of_lt (show pair (hidden t r) j < modulus by unfold modulus; omega),
      Nat.mod_eq_of_lt (h.canonical r rt (b + j) (by omega))] at eq
  have stable : ∀ i ≤ r, t i (b + j) = t 0 (b + j) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [h.stable i (by omega) _ (by omega) (by omega), ih (by omega)]
  exact ((stable r (Nat.le_refl r)).symm.trans eq.symm)

-- The same bytes enter the two commitment messages in the statement.
theorem amountBytes (h : Satisfies p t) :
    (∀ i < 32, hidden t 120 i < 256) ∧ (∀ i < 32, hidden t 984 i < 256) :=
  ⟨(decode h (by decide) (by decide) (by decide) h.input).1.2,
   (decode h (by decide) (by decide) (by decide) h.rest).1.2⟩

def carry (v : Word) (j : Nat) : Nat :=
  if j = 0 ∨ j = 6 then 0
  else v (3814 + 2 * (j - 1)) + (v (3815 + 2 * (j - 1)) + v (3815 + 2 * (j - 1)))

private theorem carryBound (h : Satisfies p t) {j : Nat} (hj : j ≤ 6) :
    carry (t 0) j ≤ 2 := by
  unfold carry
  split
  · decide
  next interior =>
    let i := j - 1
    have small : ∀ k < 10, t 0 (3814 + k) ≤ 1 := by
      intro k hk
      exact asBit (h.canonical 0 (by decide) _ (by omega)) (h.carryBits k hk)
    have lo := small (2 * i) (by omega)
    have hi := small (2 * i + 1) (by omega)
    rw [show 3814 + (2 * i + 1) = 3815 + 2 * i by omega] at hi
    change t 0 (3814 + 2 * i) + (t 0 (3815 + 2 * i) + t 0 (3815 + 2 * i)) ≤ 2
    have hz := zeroProduct (h.exclusive i (by omega))
    rw [Nat.mod_eq_of_lt (h.canonical 0 (by decide) (3814 + 2 * i) (by omega)),
        Nat.mod_eq_of_lt (h.canonical 0 (by decide) (3815 + 2 * i) (by omega))] at hz
    omega

private theorem liftRow (h : Satisfies p t) {j : Nat} (hj : j < 6) :
    (pair (published p 163) j + t 0 (3808+j) + pair (published p 195) j + carry (t 0) j) % modulus =
    (t 0 (3802+j) + 65536 * carry (t 0) (j+1)) % modulus := by
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [modulus, pair, published, carry] using h.rows.limb0
  · simpa [modulus, pair, published, carry] using h.rows.limb1
  · simpa [modulus, pair, published, carry] using h.rows.limb2
  · simpa [modulus, pair, published, carry] using h.rows.limb3
  · simpa [modulus, pair, published, carry] using h.rows.limb4
  · simpa [modulus, pair, published, carry] using h.rows.limb5

-- Both sides are at most 196607. Field equality therefore gives equality
-- as natural numbers, including the columns at either end of the word.
private theorem exactRow {out rest fee input c d : Nat}
    (ho : out < 65536) (hr : rest < 65536) (hf : fee < 65536) (hv : input < 65536)
    (hc : c ≤ 2) (hd : d ≤ 2)
    (eq : (out + rest + fee + c) % modulus = (input + 65536 * d) % modulus) :
    out + rest + fee + c = input + 65536 * d := by
  have l : out + rest + fee + c < modulus := by unfold modulus; omega
  have r : input + 65536 * d < modulus := by unfold modulus; omega
  rwa [Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt r] at eq

private theorem combine {out rest fee input c : Word}
    (ho : encoded out) (hr : encoded rest) (hf : encoded fee) (hv : encoded input)
    (start : c 0 = 0) (finish : c 6 = 0)
    (step : ∀ j < 6, pair out j + pair rest j + pair fee j + c j =
        pair input j + 65536 * c (j+1)) :
    amount input = amount out + amount rest + amount fee := by
  have h0 := step 0 (by decide)
  have h1 := step 1 (by decide)
  have h2 := step 2 (by decide)
  have h3 := step 3 (by decide)
  have h4 := step 4 (by decide)
  have h5 := step 5 (by decide)
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5
  rw [packEq hv, packEq ho, packEq hr, packEq hf]
  omega

/-- Conservation for any trace satisfying the projected arithmetic assertions.
    The four words are read directly from their byte positions in the private
    input and public fields. The equation is over natural numbers. -/
theorem conservation (h : Satisfies p t) :
    amount (hidden t 120) < 2^96 ∧ amount (published p 163) < 2^96 ∧
    amount (hidden t 984) < 2^96 ∧ amount (published p 195) < 2^96 ∧
    amount (hidden t 120) = amount (published p 163) +
      amount (hidden t 984) + amount (published p 195) := by
  obtain ⟨hv, iv⟩ := decode h (by decide) (by decide) (by decide) h.input
  obtain ⟨hr, ir⟩ := decode h (by decide) (by decide) (by decide) h.rest
  have ho : encoded (published p 163) := ⟨h.outHigh, fun i hi => h.bytes (163+i) (by omega)⟩
  have hf : encoded (published p 195) := ⟨h.feeHigh, fun i hi => h.bytes (195+i) (by omega)⟩
  refine ⟨amountBound hv, amountBound ho, amountBound hr, amountBound hf, ?_⟩
  apply combine (c := carry (t 0)) ho hr hf hv (by simp [carry]) (by simp [carry])
  intro j hj
  have eq := liftRow h hj
  rw [ir j hj, iv j hj] at eq
  exact exactRow (pairBound ho hj) (pairBound hr hj) (pairBound hf hj) (pairBound hv hj)
    (carryBound h (by omega)) (carryBound h (by omega)) eq

/-- Successive reveals of one balance. The equality of consecutive amounts
    is required here. Authentication of the particular coin being spent
    and uniqueness of the spend are separate ledger obligations. -/
inductive Sequence : Nat → Nat → Nat → Nat → Prop where
  | empty (balance : Nat) : Sequence balance 0 0 balance
  | step {pub tr paid fees left} (h : Satisfies pub tr)
      (rest : Sequence (amount (hidden tr 984)) paid fees left) :
      Sequence (amount (hidden tr 120)) (amount (published pub 163) + paid)
        (amount (published pub 195) + fees) left

theorem sequenceConservation {start paid fees left : Nat}
    (h : Sequence start paid fees left) : start = paid + left + fees := by
  induction h with
  | empty => omega
  | step ok _ ih =>
    have eq := (conservation ok).2.2.2.2
    omega

theorem emptyCannotPay {paid fees left : Nat} (h : Sequence 0 paid fees left) :
    paid = 0 ∧ fees = 0 ∧ left = 0 := by
  have eq := sequenceConservation h
  omega

#print axioms amountBytes
#print axioms conservation
#print axioms sequenceConservation
#print axioms emptyCannotPay
end Ghost
