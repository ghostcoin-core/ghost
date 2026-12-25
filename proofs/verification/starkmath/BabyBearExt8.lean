/- Degree-8 binomial extension EF8 = F_p[X] / (X^8 - W) over BabyBear with W = 11
   (matching p3-baby-bear BinomialExtensionData<8> and proofs/src/layers/tables.rs).
   Proves all commutative ring axioms, exact field inverse via the 3-level quadratic
   norm tower (F_p -> F_p[X^4] -> F_p[X^2] -> F_p[X]), base-field embedding
   homomorphism & injectivity, exact coordinate convolution matching ext_mul,
   and exact challenge-space bounds 2^247 < p^8 < 2^248. -/
import BabyBearField

namespace Ghost.StarkMath

/-! ### Additional elementary BB arithmetic lemmas -/

namespace BB

theorem neg_zero : -(0 : BB) = 0 := by decide

theorem add_left_cancel {a b c : BB} (h : a + b = a + c) : b = c := by
  calc b = (-a + a) + b := by rw [add_comm (-a) a, add_neg_cancel, zero_add]
    _ = -a + (a + b) := add_assoc _ _ _
    _ = -a + (a + c) := by rw [h]
    _ = (-a + a) + c := (add_assoc _ _ _).symm
    _ = c := by rw [add_comm (-a) a, add_neg_cancel, zero_add]

theorem neg_neg (a : BB) : -(-a) = a := by
  apply add_left_cancel (a := -a)
  rw [add_neg_cancel, add_comm (-a) a, add_neg_cancel]

theorem neg_add (a b : BB) : -(a + b) = -a + (-b) := by
  apply add_left_cancel (a := a + b)
  rw [add_neg_cancel]
  symm
  calc a + b + (-a + -b) = a + (b + (-a + -b)) := add_assoc _ _ _
    _ = a + ((-a + -b) + b) := by rw [add_comm b (-a + -b)]
    _ = a + (-a + (-b + b)) := by rw [add_assoc]
    _ = a + (-a + 0) := by rw [add_comm (-b) b, add_neg_cancel]
    _ = 0 := by rw [add_zero, add_neg_cancel]

theorem mul_neg (a b : BB) : a * (-b) = -(a * b) := by
  apply add_left_cancel (a := a * b)
  rw [add_neg_cancel, ← left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (a b : BB) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_eq_self_imp_zero {a : BB} (h : -a = a) : a = 0 := by
  have hsum : ((1 : BB) + 1) * a = 0 := by
    rw [right_distrib, one_mul]
    conv => rhs; rw [← add_neg_cancel a]
    rw [h]
  rcases mul_eq_zero hsum with h2 | ha
  · exact False.elim (two_ne_zero h2)
  · exact ha

theorem mul_left_comm (a b c : BB) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem add_left_comm (a b c : BB) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

end BB

/-! ### Degree-8 Binomial Extension EF8 = F_p[X] / (X^8 - W) -/

structure EF8 where
  c0 : BB
  c1 : BB
  c2 : BB
  c3 : BB
  c4 : BB
  c5 : BB
  c6 : BB
  c7 : BB
deriving DecidableEq, Repr

namespace EF8

theorem ext {a b : EF8}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3)
    (h4 : a.c4 = b.c4) (h5 : a.c5 = b.c5) (h6 : a.c6 = b.c6) (h7 : a.c7 = b.c7) :
    a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; rfl

def zero : EF8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def one : EF8 := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩

def embedBase (x : BB) : EF8 := ⟨x, 0, 0, 0, 0, 0, 0, 0⟩

def add (a b : EF8) : EF8 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3,
   a.c4 + b.c4, a.c5 + b.c5, a.c6 + b.c6, a.c7 + b.c7⟩

def neg (a : EF8) : EF8 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6, -a.c7⟩

def sub (a b : EF8) : EF8 := add a (neg b)

def scalarMul (s : BB) (a : EF8) : EF8 :=
  ⟨s * a.c0, s * a.c1, s * a.c2, s * a.c3,
   s * a.c4, s * a.c5, s * a.c6, s * a.c7⟩

/-- Multiplication by the indeterminate X in F_p[X] / (X^8 - W). -/
def mulX (a : EF8) : EF8 :=
  ⟨BB.W * a.c7, a.c0, a.c1, a.c2, a.c3, a.c4, a.c5, a.c6⟩

instance : Zero EF8 := ⟨zero⟩
instance : One EF8 := ⟨one⟩
instance : Add EF8 := ⟨add⟩
instance : Neg EF8 := ⟨neg⟩
instance : Sub EF8 := ⟨sub⟩

/-- One Horner step: s • b + X * acc. -/
private def horner (s : BB) (b acc : EF8) : EF8 :=
  scalarMul s b + mulX acc

/-- Exact Horner multiplication in F_p[X] / (X^8 - W). -/
def mul (a b : EF8) : EF8 :=
  horner a.c0 b (horner a.c1 b (horner a.c2 b (horner a.c3 b
    (horner a.c4 b (horner a.c5 b (horner a.c6 b (horner a.c7 b 0)))))))

instance : Mul EF8 := ⟨mul⟩

-- Coordinate projections for clean rewriting
private theorem zero_c0 : (0 : EF8).c0 = 0 := rfl
private theorem zero_c1 : (0 : EF8).c1 = 0 := rfl
private theorem zero_c2 : (0 : EF8).c2 = 0 := rfl
private theorem zero_c3 : (0 : EF8).c3 = 0 := rfl
private theorem zero_c4 : (0 : EF8).c4 = 0 := rfl
private theorem zero_c5 : (0 : EF8).c5 = 0 := rfl
private theorem zero_c6 : (0 : EF8).c6 = 0 := rfl
private theorem zero_c7 : (0 : EF8).c7 = 0 := rfl

private theorem one_c0 : (1 : EF8).c0 = 1 := rfl
private theorem one_c1 : (1 : EF8).c1 = 0 := rfl
private theorem one_c2 : (1 : EF8).c2 = 0 := rfl
private theorem one_c3 : (1 : EF8).c3 = 0 := rfl
private theorem one_c4 : (1 : EF8).c4 = 0 := rfl
private theorem one_c5 : (1 : EF8).c5 = 0 := rfl
private theorem one_c6 : (1 : EF8).c6 = 0 := rfl
private theorem one_c7 : (1 : EF8).c7 = 0 := rfl

private theorem add_c0 (a b : EF8) : (a + b).c0 = a.c0 + b.c0 := rfl
private theorem add_c1 (a b : EF8) : (a + b).c1 = a.c1 + b.c1 := rfl
private theorem add_c2 (a b : EF8) : (a + b).c2 = a.c2 + b.c2 := rfl
private theorem add_c3 (a b : EF8) : (a + b).c3 = a.c3 + b.c3 := rfl
private theorem add_c4 (a b : EF8) : (a + b).c4 = a.c4 + b.c4 := rfl
private theorem add_c5 (a b : EF8) : (a + b).c5 = a.c5 + b.c5 := rfl
private theorem add_c6 (a b : EF8) : (a + b).c6 = a.c6 + b.c6 := rfl
private theorem add_c7 (a b : EF8) : (a + b).c7 = a.c7 + b.c7 := rfl

private theorem neg_c0 (a : EF8) : (-a).c0 = -a.c0 := rfl
private theorem neg_c1 (a : EF8) : (-a).c1 = -a.c1 := rfl
private theorem neg_c2 (a : EF8) : (-a).c2 = -a.c2 := rfl
private theorem neg_c3 (a : EF8) : (-a).c3 = -a.c3 := rfl
private theorem neg_c4 (a : EF8) : (-a).c4 = -a.c4 := rfl
private theorem neg_c5 (a : EF8) : (-a).c5 = -a.c5 := rfl
private theorem neg_c6 (a : EF8) : (-a).c6 = -a.c6 := rfl
private theorem neg_c7 (a : EF8) : (-a).c7 = -a.c7 := rfl

private theorem sub_c0 (a b : EF8) : (a - b).c0 = a.c0 + -b.c0 := rfl
private theorem sub_c1 (a b : EF8) : (a - b).c1 = a.c1 + -b.c1 := rfl
private theorem sub_c2 (a b : EF8) : (a - b).c2 = a.c2 + -b.c2 := rfl
private theorem sub_c3 (a b : EF8) : (a - b).c3 = a.c3 + -b.c3 := rfl
private theorem sub_c4 (a b : EF8) : (a - b).c4 = a.c4 + -b.c4 := rfl
private theorem sub_c5 (a b : EF8) : (a - b).c5 = a.c5 + -b.c5 := rfl
private theorem sub_c6 (a b : EF8) : (a - b).c6 = a.c6 + -b.c6 := rfl
private theorem sub_c7 (a b : EF8) : (a - b).c7 = a.c7 + -b.c7 := rfl

private theorem smul_c0 (s : BB) (a : EF8) : (scalarMul s a).c0 = s * a.c0 := rfl
private theorem smul_c1 (s : BB) (a : EF8) : (scalarMul s a).c1 = s * a.c1 := rfl
private theorem smul_c2 (s : BB) (a : EF8) : (scalarMul s a).c2 = s * a.c2 := rfl
private theorem smul_c3 (s : BB) (a : EF8) : (scalarMul s a).c3 = s * a.c3 := rfl
private theorem smul_c4 (s : BB) (a : EF8) : (scalarMul s a).c4 = s * a.c4 := rfl
private theorem smul_c5 (s : BB) (a : EF8) : (scalarMul s a).c5 = s * a.c5 := rfl
private theorem smul_c6 (s : BB) (a : EF8) : (scalarMul s a).c6 = s * a.c6 := rfl
private theorem smul_c7 (s : BB) (a : EF8) : (scalarMul s a).c7 = s * a.c7 := rfl

private theorem mulX_c0 (a : EF8) : (mulX a).c0 = BB.W * a.c7 := rfl
private theorem mulX_c1 (a : EF8) : (mulX a).c1 = a.c0 := rfl
private theorem mulX_c2 (a : EF8) : (mulX a).c2 = a.c1 := rfl
private theorem mulX_c3 (a : EF8) : (mulX a).c3 = a.c2 := rfl
private theorem mulX_c4 (a : EF8) : (mulX a).c4 = a.c3 := rfl
private theorem mulX_c5 (a : EF8) : (mulX a).c5 = a.c4 := rfl
private theorem mulX_c6 (a : EF8) : (mulX a).c6 = a.c5 := rfl
private theorem mulX_c7 (a : EF8) : (mulX a).c7 = a.c6 := rfl

theorem one_ne_zero : (1 : EF8) ≠ 0 := by
  intro h; exact BB.one_ne_zero (congrArg EF8.c0 h)

theorem two_ne_zero : (1 : EF8) + 1 ≠ 0 := by
  intro h; exact BB.two_ne_zero (congrArg EF8.c0 h)

/-! ### Additive group & scalar-action laws -/

theorem add_comm (a b : EF8) : a + b = b + a :=
  ext (BB.add_comm _ _) (BB.add_comm _ _) (BB.add_comm _ _) (BB.add_comm _ _)
      (BB.add_comm _ _) (BB.add_comm _ _) (BB.add_comm _ _) (BB.add_comm _ _)

theorem add_assoc (a b c : EF8) : a + b + c = a + (b + c) :=
  ext (BB.add_assoc _ _ _) (BB.add_assoc _ _ _) (BB.add_assoc _ _ _) (BB.add_assoc _ _ _)
      (BB.add_assoc _ _ _) (BB.add_assoc _ _ _) (BB.add_assoc _ _ _) (BB.add_assoc _ _ _)

theorem zero_add (a : EF8) : 0 + a = a :=
  ext (BB.zero_add _) (BB.zero_add _) (BB.zero_add _) (BB.zero_add _)
      (BB.zero_add _) (BB.zero_add _) (BB.zero_add _) (BB.zero_add _)

theorem add_zero (a : EF8) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : EF8) : a + (-a) = 0 :=
  ext (BB.add_neg_cancel _) (BB.add_neg_cancel _) (BB.add_neg_cancel _) (BB.add_neg_cancel _)
      (BB.add_neg_cancel _) (BB.add_neg_cancel _) (BB.add_neg_cancel _) (BB.add_neg_cancel _)

theorem sub_eq_add_neg (a b : EF8) : a - b = a + (-b) := rfl

private theorem add_add_add_comm (a b c d : EF8) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

theorem neg_zero : -(0 : EF8) = 0 :=
  ext BB.neg_zero BB.neg_zero BB.neg_zero BB.neg_zero BB.neg_zero BB.neg_zero BB.neg_zero BB.neg_zero

theorem neg_add (a b : EF8) : -(a + b) = -a + -b :=
  ext (BB.neg_add _ _) (BB.neg_add _ _) (BB.neg_add _ _) (BB.neg_add _ _)
      (BB.neg_add _ _) (BB.neg_add _ _) (BB.neg_add _ _) (BB.neg_add _ _)

theorem neg_neg (a : EF8) : -(-a) = a :=
  ext (BB.neg_neg _) (BB.neg_neg _) (BB.neg_neg _) (BB.neg_neg _)
      (BB.neg_neg _) (BB.neg_neg _) (BB.neg_neg _) (BB.neg_neg _)

theorem scalarMul_zero (s : BB) : scalarMul s 0 = 0 :=
  ext (BB.mul_zero _) (BB.mul_zero _) (BB.mul_zero _) (BB.mul_zero _)
      (BB.mul_zero _) (BB.mul_zero _) (BB.mul_zero _) (BB.mul_zero _)

theorem zero_scalarMul (a : EF8) : scalarMul 0 a = 0 :=
  ext (BB.zero_mul _) (BB.zero_mul _) (BB.zero_mul _) (BB.zero_mul _)
      (BB.zero_mul _) (BB.zero_mul _) (BB.zero_mul _) (BB.zero_mul _)

theorem one_scalarMul (a : EF8) : scalarMul 1 a = a :=
  ext (BB.one_mul _) (BB.one_mul _) (BB.one_mul _) (BB.one_mul _)
      (BB.one_mul _) (BB.one_mul _) (BB.one_mul _) (BB.one_mul _)

theorem scalarMul_add (s : BB) (a b : EF8) :
    scalarMul s (a + b) = scalarMul s a + scalarMul s b :=
  ext (BB.left_distrib _ _ _) (BB.left_distrib _ _ _) (BB.left_distrib _ _ _) (BB.left_distrib _ _ _)
      (BB.left_distrib _ _ _) (BB.left_distrib _ _ _) (BB.left_distrib _ _ _) (BB.left_distrib _ _ _)

theorem add_scalarMul (s t : BB) (a : EF8) :
    scalarMul (s + t) a = scalarMul s a + scalarMul t a :=
  ext (BB.right_distrib _ _ _) (BB.right_distrib _ _ _) (BB.right_distrib _ _ _) (BB.right_distrib _ _ _)
      (BB.right_distrib _ _ _) (BB.right_distrib _ _ _) (BB.right_distrib _ _ _) (BB.right_distrib _ _ _)

theorem scalarMul_assoc (s t : BB) (a : EF8) :
    scalarMul (s * t) a = scalarMul s (scalarMul t a) :=
  ext (BB.mul_assoc _ _ _) (BB.mul_assoc _ _ _) (BB.mul_assoc _ _ _) (BB.mul_assoc _ _ _)
      (BB.mul_assoc _ _ _) (BB.mul_assoc _ _ _) (BB.mul_assoc _ _ _) (BB.mul_assoc _ _ _)

theorem scalarMul_neg (s : BB) (a : EF8) : scalarMul s (-a) = -(scalarMul s a) :=
  ext (BB.mul_neg _ _) (BB.mul_neg _ _) (BB.mul_neg _ _) (BB.mul_neg _ _)
      (BB.mul_neg _ _) (BB.mul_neg _ _) (BB.mul_neg _ _) (BB.mul_neg _ _)

theorem neg_scalarMul (s : BB) (a : EF8) : scalarMul (-s) a = -(scalarMul s a) :=
  ext (BB.neg_mul _ _) (BB.neg_mul _ _) (BB.neg_mul _ _) (BB.neg_mul _ _)
      (BB.neg_mul _ _) (BB.neg_mul _ _) (BB.neg_mul _ _) (BB.neg_mul _ _)

/-! ### Shift-by-X operator, Horner step & commutative ring laws -/

theorem mulX_zero : mulX 0 = 0 :=
  ext (BB.mul_zero _) rfl rfl rfl rfl rfl rfl rfl

theorem mulX_add (a b : EF8) : mulX (a + b) = mulX a + mulX b :=
  ext (BB.left_distrib _ _ _) rfl rfl rfl rfl rfl rfl rfl

theorem mulX_neg (a : EF8) : mulX (-a) = -(mulX a) :=
  ext (BB.mul_neg _ _) rfl rfl rfl rfl rfl rfl rfl

theorem mulX_scalarMul (s : BB) (a : EF8) : mulX (scalarMul s a) = scalarMul s (mulX a) :=
  ext (BB.mul_left_comm _ _ _) rfl rfl rfl rfl rfl rfl rfl

theorem mulX_eight (a : EF8) :
    mulX (mulX (mulX (mulX (mulX (mulX (mulX (mulX a))))))) = scalarMul BB.W a :=
  rfl

private theorem horner_add_right (c : BB) (b1 b2 a1 a2 : EF8) :
    horner c (b1 + b2) (a1 + a2) = horner c b1 a1 + horner c b2 a2 := by
  simp only [horner, scalarMul_add, mulX_add]
  exact add_add_add_comm _ _ _ _

private theorem horner_add_right_zero (c : BB) (b1 b2 : EF8) :
    horner c (b1 + b2) 0 = horner c b1 0 + horner c b2 0 := by
  have h := horner_add_right c b1 b2 0 0
  rwa [add_zero] at h

private theorem horner_add_left (c1 c2 : BB) (b a1 a2 : EF8) :
    horner (c1 + c2) b (a1 + a2) = horner c1 b a1 + horner c2 b a2 := by
  simp only [horner, add_scalarMul, mulX_add]
  exact add_add_add_comm _ _ _ _

private theorem horner_add_left_zero (c1 c2 : BB) (b : EF8) :
    horner (c1 + c2) b 0 = horner c1 b 0 + horner c2 b 0 := by
  have h := horner_add_left c1 c2 b 0 0
  rwa [add_zero] at h

private theorem horner_smul_left (s c : BB) (b acc : EF8) :
    horner (s * c) b (scalarMul s acc) = scalarMul s (horner c b acc) := by
  simp only [horner, scalarMul_assoc, scalarMul_add, mulX_scalarMul]

private theorem horner_smul_left_zero (s c : BB) (b : EF8) :
    horner (s * c) b 0 = scalarMul s (horner c b 0) := by
  have h := horner_smul_left s c b 0
  rwa [scalarMul_zero] at h

private theorem horner_smul_right (s c : BB) (b acc : EF8) :
    horner c (scalarMul s b) (scalarMul s acc) = scalarMul s (horner c b acc) := by
  rw [horner, horner, ← scalarMul_assoc, BB.mul_comm c s, scalarMul_assoc,
    mulX_scalarMul, ← scalarMul_add]

private theorem horner_smul_right_zero (s c : BB) (b : EF8) :
    horner c (scalarMul s b) 0 = scalarMul s (horner c b 0) := by
  have h := horner_smul_right s c b 0
  rwa [scalarMul_zero] at h

private theorem horner_mulX (c : BB) (b acc : EF8) :
    horner c (mulX b) (mulX acc) = mulX (horner c b acc) := by
  simp only [horner, mulX_add, mulX_scalarMul]

private theorem horner_mulX_zero (c : BB) (b : EF8) :
    horner c (mulX b) 0 = mulX (horner c b 0) := by
  have h := horner_mulX c b 0
  rwa [mulX_zero] at h

private theorem mul_def (a b : EF8) :
    a * b = horner a.c0 b (horner a.c1 b (horner a.c2 b (horner a.c3 b
      (horner a.c4 b (horner a.c5 b (horner a.c6 b (horner a.c7 b 0))))))) := rfl

theorem left_distrib (a b c : EF8) : a * (b + c) = a * b + a * c := by
  simp only [mul_def, horner_add_right_zero, horner_add_right]

theorem right_distrib (a b c : EF8) : (a + b) * c = a * c + b * c := by
  simp only [mul_def, add_c0, add_c1, add_c2, add_c3, add_c4, add_c5, add_c6, add_c7,
    horner_add_left_zero, horner_add_left]

theorem scalarMul_mul (s : BB) (a b : EF8) : scalarMul s a * b = scalarMul s (a * b) := by
  simp only [mul_def, smul_c0, smul_c1, smul_c2, smul_c3, smul_c4, smul_c5, smul_c6, smul_c7,
    horner_smul_left_zero, horner_smul_left]

theorem mul_scalarMul (s : BB) (a b : EF8) : a * scalarMul s b = scalarMul s (a * b) := by
  simp only [mul_def, horner_smul_right_zero, horner_smul_right]

theorem mul_mulX (a b : EF8) : a * mulX b = mulX (a * b) := by
  simp only [mul_def, horner_mulX_zero, horner_mulX]

theorem mulX_mul (a b : EF8) : mulX a * b = mulX (a * b) := by
  simp only [mul_def, mulX_c0, mulX_c1, mulX_c2, mulX_c3, mulX_c4, mulX_c5, mulX_c6, mulX_c7,
    horner, mulX_zero, add_zero, mulX_add, mulX_eight, scalarMul_assoc]
  rw [add_comm (scalarMul BB.W (scalarMul a.c7 b))]
  simp only [add_assoc]

theorem one_mul (a : EF8) : 1 * a = a := by
  simp only [mul_def, one_c0, one_c1, one_c2, one_c3, one_c4, one_c5, one_c6, one_c7,
    horner, zero_scalarMul, one_scalarMul, mulX_zero, add_zero]

theorem mul_one (a : EF8) : a * 1 = a := by
  apply ext <;>
    simp only [mul_def, horner, add_c0, add_c1, add_c2, add_c3, add_c4, add_c5, add_c6, add_c7,
      smul_c0, smul_c1, smul_c2, smul_c3, smul_c4, smul_c5, smul_c6, smul_c7,
      mulX_c0, mulX_c1, mulX_c2, mulX_c3, mulX_c4, mulX_c5, mulX_c6, mulX_c7,
      zero_c0, zero_c1, zero_c2, zero_c3, zero_c4, zero_c5, zero_c6, zero_c7,
      one_c0, one_c1, one_c2, one_c3, one_c4, one_c5, one_c6, one_c7,
      BB.mul_one, BB.mul_zero, BB.zero_add, BB.add_zero]

theorem zero_mul (a : EF8) : 0 * a = 0 := by
  simp only [mul_def, zero_c0, zero_c1, zero_c2, zero_c3, zero_c4, zero_c5, zero_c6, zero_c7,
    horner, zero_scalarMul, mulX_zero, add_zero]

theorem mul_zero (a : EF8) : a * 0 = 0 := by
  simp only [mul_def, horner, scalarMul_zero, mulX_zero, add_zero]

theorem mul_assoc (a b c : EF8) : a * b * c = a * (b * c) := by
  conv => lhs; rw [mul_def a b]
  simp only [horner, right_distrib, mulX_mul, scalarMul_mul, zero_mul]
  rfl

theorem mul_comm (a b : EF8) : a * b = b * a := by
  conv => lhs; rw [← mul_one b, mul_def b 1]
  simp only [horner, left_distrib, mul_mulX, mul_scalarMul, mul_one, mul_zero]
  rfl

theorem mul_neg (a b : EF8) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = 0 := by rw [← left_distrib, add_neg_cancel, mul_zero]
  calc a * (-b) = (-(a * b) + a * b) + a * (-b) := by
          rw [add_comm (-(a * b)), add_neg_cancel, zero_add]
    _ = -(a * b) + (a * b + a * (-b)) := add_assoc _ _ _
    _ = -(a * b) := by rw [h, add_zero]

theorem neg_mul (a b : EF8) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

/-! ### Base-field embedding homomorphism & injectivity -/

theorem embedBase_zero : embedBase 0 = 0 := rfl
theorem embedBase_one : embedBase 1 = 1 := rfl

theorem embedBase_eq_scalarMul (x : BB) : embedBase x = scalarMul x 1 :=
  ext (BB.mul_one x).symm (BB.mul_zero x).symm (BB.mul_zero x).symm (BB.mul_zero x).symm
      (BB.mul_zero x).symm (BB.mul_zero x).symm (BB.mul_zero x).symm (BB.mul_zero x).symm

theorem embedBase_add (a b : BB) : embedBase (a + b) = embedBase a + embedBase b :=
  ext rfl (BB.add_zero 0).symm (BB.add_zero 0).symm (BB.add_zero 0).symm
      (BB.add_zero 0).symm (BB.add_zero 0).symm (BB.add_zero 0).symm (BB.add_zero 0).symm

theorem embedBase_mul (a b : BB) : embedBase (a * b) = embedBase a * embedBase b := by
  rw [embedBase_eq_scalarMul, embedBase_eq_scalarMul, embedBase_eq_scalarMul,
    scalarMul_mul, mul_scalarMul, one_mul, scalarMul_assoc]

theorem embedBase_inj {a b : BB} (h : embedBase a = embedBase b) : a = b :=
  congrArg EF8.c0 h

/-! ### Coordinate convolution formula matching proofs/src/layers/tables.rs ext_mul -/

/-- Exact degree-8 binomial convolution matching `ext_mul` in proofs/src/layers/tables.rs. -/
def mulDirect (a b : EF8) : EF8 :=
  ⟨ a.c0 * b.c0 + BB.W * (a.c1 * b.c7 + a.c2 * b.c6 + a.c3 * b.c5 + a.c4 * b.c4 + a.c5 * b.c3 + a.c6 * b.c2 + a.c7 * b.c1),
    a.c0 * b.c1 + a.c1 * b.c0 + BB.W * (a.c2 * b.c7 + a.c3 * b.c6 + a.c4 * b.c5 + a.c5 * b.c4 + a.c6 * b.c3 + a.c7 * b.c2),
    a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + BB.W * (a.c3 * b.c7 + a.c4 * b.c6 + a.c5 * b.c5 + a.c6 * b.c4 + a.c7 * b.c3),
    a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 + BB.W * (a.c4 * b.c7 + a.c5 * b.c6 + a.c6 * b.c5 + a.c7 * b.c4),
    a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0 + BB.W * (a.c5 * b.c7 + a.c6 * b.c6 + a.c7 * b.c5),
    a.c0 * b.c5 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1 + a.c5 * b.c0 + BB.W * (a.c6 * b.c7 + a.c7 * b.c6),
    a.c0 * b.c6 + a.c1 * b.c5 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2 + a.c5 * b.c1 + a.c6 * b.c0 + BB.W * (a.c7 * b.c7),
    a.c0 * b.c7 + a.c1 * b.c6 + a.c2 * b.c5 + a.c3 * b.c4 + a.c4 * b.c3 + a.c5 * b.c2 + a.c6 * b.c1 + a.c7 * b.c0 ⟩

theorem mul_eq_mulDirect (a b : EF8) : a * b = mulDirect a b := by
  apply ext <;>
    simp only [mul_def, mulDirect, horner,
      add_c0, add_c1, add_c2, add_c3, add_c4, add_c5, add_c6, add_c7,
      smul_c0, smul_c1, smul_c2, smul_c3, smul_c4, smul_c5, smul_c6, smul_c7,
      mulX_c0, mulX_c1, mulX_c2, mulX_c3, mulX_c4, mulX_c5, mulX_c6, mulX_c7,
      zero_c0, zero_c1, zero_c2, zero_c3, zero_c4, zero_c5, zero_c6, zero_c7,
      BB.mul_zero, BB.add_zero, BB.left_distrib, BB.add_assoc]

/-! ### Exact field inverse via 3-level quadratic norm tower -/

/-- Automorphism X ↦ -X fixing the degree-4 subfield F_p[X^2]. -/
def conj4 (a : EF8) : EF8 :=
  ⟨a.c0, -a.c1, a.c2, -a.c3, a.c4, -a.c5, a.c6, -a.c7⟩

/-- Involution X^2 ↦ -X^2 on F_p[X^2], fixing the quadratic subfield F_p[X^4]. -/
def conj2 (a : EF8) : EF8 :=
  ⟨a.c0, a.c1, -a.c2, -a.c3, a.c4, a.c5, -a.c6, -a.c7⟩

/-- Involution X^4 ↦ -X^4 on F_p[X^4], fixing the base field F_p. -/
def conj1 (a : EF8) : EF8 :=
  ⟨a.c0, a.c1, a.c2, a.c3, -a.c4, -a.c5, -a.c6, -a.c7⟩

def IsF4 (a : EF8) : Prop := a.c1 = 0 ∧ a.c3 = 0 ∧ a.c5 = 0 ∧ a.c7 = 0
def IsF2 (a : EF8) : Prop := IsF4 a ∧ a.c2 = 0 ∧ a.c6 = 0

private theorem conj4_zero : conj4 0 = 0 :=
  ext rfl BB.neg_zero rfl BB.neg_zero rfl BB.neg_zero rfl BB.neg_zero

private theorem conj4_add (a b : EF8) : conj4 (a + b) = conj4 a + conj4 b :=
  ext rfl (BB.neg_add _ _) rfl (BB.neg_add _ _) rfl (BB.neg_add _ _) rfl (BB.neg_add _ _)

private theorem conj4_scalarMul (s : BB) (a : EF8) : conj4 (scalarMul s a) = scalarMul s (conj4 a) :=
  ext rfl (BB.mul_neg _ _).symm rfl (BB.mul_neg _ _).symm
      rfl (BB.mul_neg _ _).symm rfl (BB.mul_neg _ _).symm

private theorem conj4_mulX (a : EF8) : conj4 (mulX a) = -(mulX (conj4 a)) :=
  ext (by change BB.W * a.c7 = -(BB.W * (-a.c7)); rw [BB.mul_neg, BB.neg_neg])
      rfl (BB.neg_neg _).symm rfl (BB.neg_neg _).symm rfl (BB.neg_neg _).symm rfl

private theorem conj4_horner (c : BB) (b acc : EF8) :
    conj4 (horner c b acc) = horner c (conj4 b) (-(conj4 acc)) := by
  rw [horner, horner, conj4_add, conj4_scalarMul, conj4_mulX, mulX_neg]

private theorem neg_conj4_horner (c : BB) (b acc : EF8) :
    -(conj4 (horner c b acc)) = horner (-c) (conj4 b) (conj4 acc) := by
  rw [conj4_horner, horner, horner, neg_add, neg_scalarMul, mulX_neg, neg_neg]

private theorem conj4_mul (a b : EF8) : conj4 (a * b) = conj4 a * conj4 b := by
  change conj4 (horner a.c0 b (horner a.c1 b (horner a.c2 b (horner a.c3 b
      (horner a.c4 b (horner a.c5 b (horner a.c6 b (horner a.c7 b 0)))))))) =
      horner a.c0 (conj4 b) (horner (-a.c1) (conj4 b) (horner a.c2 (conj4 b) (horner (-a.c3) (conj4 b)
      (horner a.c4 (conj4 b) (horner (-a.c5) (conj4 b) (horner a.c6 (conj4 b) (horner (-a.c7) (conj4 b) 0)))))))
  rw [conj4_horner, neg_conj4_horner, conj4_horner, neg_conj4_horner,
      conj4_horner, neg_conj4_horner, conj4_horner, neg_conj4_horner, conj4_zero]

private theorem conj4_conj4 (a : EF8) : conj4 (conj4 a) = a :=
  ext rfl (BB.neg_neg _) rfl (BB.neg_neg _) rfl (BB.neg_neg _) rfl (BB.neg_neg _)

private theorem norm4_isF4 (a : EF8) : IsF4 (a * conj4 a) := by
  have hfix : conj4 (a * conj4 a) = a * conj4 a := by
    rw [conj4_mul, conj4_conj4, mul_comm]
  exact ⟨BB.neg_eq_self_imp_zero (congrArg EF8.c1 hfix),
         BB.neg_eq_self_imp_zero (congrArg EF8.c3 hfix),
         BB.neg_eq_self_imp_zero (congrArg EF8.c5 hfix),
         BB.neg_eq_self_imp_zero (congrArg EF8.c7 hfix)⟩

private theorem conj2_zero : conj2 0 = 0 :=
  ext rfl rfl BB.neg_zero BB.neg_zero rfl rfl BB.neg_zero BB.neg_zero

private theorem conj2_add (a b : EF8) : conj2 (a + b) = conj2 a + conj2 b :=
  ext rfl rfl (BB.neg_add _ _) (BB.neg_add _ _) rfl rfl (BB.neg_add _ _) (BB.neg_add _ _)

private theorem conj2_scalarMul (s : BB) (a : EF8) : conj2 (scalarMul s a) = scalarMul s (conj2 a) :=
  ext rfl rfl (BB.mul_neg _ _).symm (BB.mul_neg _ _).symm
      rfl rfl (BB.mul_neg _ _).symm (BB.mul_neg _ _).symm

private theorem conj2_mulX2 (a : EF8) : conj2 (mulX (mulX a)) = -(mulX (mulX (conj2 a))) :=
  ext (by change BB.W * a.c6 = -(BB.W * (-a.c6)); rw [BB.mul_neg, BB.neg_neg])
      (by change BB.W * a.c7 = -(BB.W * (-a.c7)); rw [BB.mul_neg, BB.neg_neg])
      rfl rfl (BB.neg_neg _).symm (BB.neg_neg _).symm rfl rfl

private theorem mul_of_isF4 {a : EF8} (ha : IsF4 a) (b : EF8) :
    a * b =
      scalarMul a.c0 b +
      mulX (mulX (scalarMul a.c2 b +
      mulX (mulX (scalarMul a.c4 b +
      mulX (mulX (scalarMul a.c6 b)))))) := by
  rcases ha with ⟨h1, h3, h5, h7⟩
  simp only [mul_def, horner, h1, h3, h5, h7, zero_scalarMul, mulX_zero, zero_add, add_zero]

private theorem conj2_step (c : BB) (b acc : EF8) :
    conj2 (scalarMul c b + mulX (mulX acc)) = scalarMul c (conj2 b) + mulX (mulX (-(conj2 acc))) := by
  rw [conj2_add, conj2_scalarMul, conj2_mulX2, mulX_neg, mulX_neg]

private theorem neg_conj2_step (c : BB) (b acc : EF8) :
    -(conj2 (scalarMul c b + mulX (mulX acc))) = scalarMul (-c) (conj2 b) + mulX (mulX (conj2 acc)) := by
  rw [conj2_step, neg_add, neg_scalarMul, mulX_neg, mulX_neg, neg_neg]

private theorem conj2_mul_isF4 {a : EF8} (ha : IsF4 a) (b : EF8) :
    conj2 (a * b) = conj2 a * conj2 b := by
  have hca : IsF4 (conj2 a) := by
    rcases ha with ⟨h1, h3, h5, h7⟩
    exact ⟨h1, by change -a.c3 = 0; rw [h3, BB.neg_zero], h5, by change -a.c7 = 0; rw [h7, BB.neg_zero]⟩
  rw [mul_of_isF4 ha b, mul_of_isF4 hca (conj2 b)]
  change conj2 (scalarMul a.c0 b +
      mulX (mulX (scalarMul a.c2 b +
      mulX (mulX (scalarMul a.c4 b +
      mulX (mulX (scalarMul a.c6 b))))))) =
      scalarMul a.c0 (conj2 b) +
      mulX (mulX (scalarMul (-a.c2) (conj2 b) +
      mulX (mulX (scalarMul a.c4 (conj2 b) +
      mulX (mulX (scalarMul (-a.c6) (conj2 b)))))))
  rw [conj2_step, neg_conj2_step, conj2_step, conj2_scalarMul, ← neg_scalarMul]

private theorem conj2_conj2 (a : EF8) : conj2 (conj2 a) = a :=
  ext rfl rfl (BB.neg_neg _) (BB.neg_neg _) rfl rfl (BB.neg_neg _) (BB.neg_neg _)

private theorem isF4_mul {a b : EF8} (ha : IsF4 a) (hb : IsF4 b) : IsF4 (a * b) := by
  have hca : conj4 a = a := by
    rcases ha with ⟨h1, h3, h5, h7⟩
    exact ext rfl (by change -a.c1 = a.c1; rw [h1, BB.neg_zero])
              rfl (by change -a.c3 = a.c3; rw [h3, BB.neg_zero])
              rfl (by change -a.c5 = a.c5; rw [h5, BB.neg_zero])
              rfl (by change -a.c7 = a.c7; rw [h7, BB.neg_zero])
  have hcb : conj4 b = b := by
    rcases hb with ⟨h1, h3, h5, h7⟩
    exact ext rfl (by change -b.c1 = b.c1; rw [h1, BB.neg_zero])
              rfl (by change -b.c3 = b.c3; rw [h3, BB.neg_zero])
              rfl (by change -b.c5 = b.c5; rw [h5, BB.neg_zero])
              rfl (by change -b.c7 = b.c7; rw [h7, BB.neg_zero])
  have hfix : conj4 (a * b) = a * b := by rw [conj4_mul, hca, hcb]
  exact ⟨BB.neg_eq_self_imp_zero (congrArg EF8.c1 hfix),
         BB.neg_eq_self_imp_zero (congrArg EF8.c3 hfix),
         BB.neg_eq_self_imp_zero (congrArg EF8.c5 hfix),
         BB.neg_eq_self_imp_zero (congrArg EF8.c7 hfix)⟩

private theorem norm2_isF2 {b : EF8} (hb : IsF4 b) : IsF2 (b * conj2 b) := by
  have hcb : IsF4 (conj2 b) := by
    rcases hb with ⟨h1, h3, h5, h7⟩
    exact ⟨h1, by change -b.c3 = 0; rw [h3, BB.neg_zero], h5, by change -b.c7 = 0; rw [h7, BB.neg_zero]⟩
  have hf4 : IsF4 (b * conj2 b) := isF4_mul hb hcb
  have hfix : conj2 (b * conj2 b) = b * conj2 b := by
    rw [conj2_mul_isF4 hb, conj2_conj2, mul_comm]
  exact ⟨hf4, BB.neg_eq_self_imp_zero (congrArg EF8.c2 hfix),
              BB.neg_eq_self_imp_zero (congrArg EF8.c6 hfix)⟩

private theorem norm1_eq_embedBase {d : EF8} (hd : IsF2 d) :
    d * conj1 d = embedBase (d.c0 * d.c0 - BB.W * (d.c4 * d.c4)) := by
  rcases hd with ⟨⟨h1, h3, h5, h7⟩, h2, h6⟩
  apply ext
  · simp only [mul_eq_mulDirect, mulDirect, conj1, embedBase, h1, h2, h3, h5, h6, h7,
      BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.add_zero, BB.zero_add, BB.mul_neg, BB.sub_eq_add_neg]
  · simp only [mul_eq_mulDirect, mulDirect, conj1, embedBase, h1, h2, h3, h5, h6, h7,
      BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.add_zero, BB.zero_add]
  · simp only [mul_eq_mulDirect, mulDirect, conj1, embedBase, h1, h2, h3, h5, h6, h7,
      BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.add_zero, BB.zero_add]
  · simp only [mul_eq_mulDirect, mulDirect, conj1, embedBase, h1, h2, h3, h5, h6, h7,
      BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.add_zero, BB.zero_add]
  · simp only [mul_eq_mulDirect, mulDirect, conj1, embedBase, h1, h2, h3, h5, h6, h7,
      BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.add_zero, BB.zero_add, BB.mul_neg,
      BB.mul_comm d.c4 d.c0]
    rw [BB.add_comm, BB.add_neg_cancel]
  · simp only [mul_eq_mulDirect, mulDirect, conj1, embedBase, h1, h2, h3, h5, h6, h7,
      BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.add_zero, BB.zero_add]
  · simp only [mul_eq_mulDirect, mulDirect, conj1, embedBase, h1, h2, h3, h5, h6, h7,
      BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.add_zero, BB.zero_add]
  · simp only [mul_eq_mulDirect, mulDirect, conj1, embedBase, h1, h2, h3, h5, h6, h7,
      BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.add_zero, BB.zero_add]

private theorem norm1_mul_isF2 {a b : EF8} (ha : IsF2 a) (hb : IsF2 b) :
    (a * b) * conj1 (a * b) = (a * conj1 a) * (b * conj1 b) := by
  have h1 : ∀ x y : EF8, IsF2 x → IsF2 y → conj1 (x * y) = conj1 x * conj1 y := by
    intro x y ⟨⟨x1, x3, x5, x7⟩, x2, x6⟩ ⟨⟨y1, y3, y5, y7⟩, y2, y6⟩
    apply ext
    · simp only [mul_eq_mulDirect, mulDirect, conj1, x1, x2, x3, x5, x6, x7, y1, y2, y3, y5, y6, y7,
        BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.add_zero, BB.zero_add, BB.mul_neg, BB.neg_mul, BB.neg_neg]
    · simp only [mul_eq_mulDirect, mulDirect, conj1, x1, x2, x3, x5, x6, x7, y1, y2, y3, y5, y6, y7,
        BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.add_zero, BB.zero_add]
    · simp only [mul_eq_mulDirect, mulDirect, conj1, x1, x2, x3, x5, x6, x7, y1, y2, y3, y5, y6, y7,
        BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.add_zero, BB.zero_add]
    · simp only [mul_eq_mulDirect, mulDirect, conj1, x1, x2, x3, x5, x6, x7, y1, y2, y3, y5, y6, y7,
        BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.add_zero, BB.zero_add]
    · simp only [mul_eq_mulDirect, mulDirect, conj1, x1, x2, x3, x5, x6, x7, y1, y2, y3, y5, y6, y7,
        BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.add_zero, BB.zero_add, BB.neg_add, BB.mul_neg, BB.neg_mul]
    · simp only [mul_eq_mulDirect, mulDirect, conj1, x1, x2, x3, x5, x6, x7, y1, y2, y3, y5, y6, y7,
        BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.add_zero, BB.zero_add]
    · simp only [mul_eq_mulDirect, mulDirect, conj1, x1, x2, x3, x5, x6, x7, y1, y2, y3, y5, y6, y7,
        BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.add_zero, BB.zero_add]
    · simp only [mul_eq_mulDirect, mulDirect, conj1, x1, x2, x3, x5, x6, x7, y1, y2, y3, y5, y6, y7,
        BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.add_zero, BB.zero_add]
  rw [h1 a b ha hb]
  calc a * b * (conj1 a * conj1 b) = a * (b * (conj1 a * conj1 b)) := mul_assoc _ _ _
    _ = a * (conj1 a * (b * conj1 b)) := by rw [← mul_assoc b, mul_comm b (conj1 a), mul_assoc]
    _ = (a * conj1 a) * (b * conj1 b) := (mul_assoc _ _ _).symm

private theorem bb_mul_sq_comm (x y : BB) : (x * y) * (x * y) = (x * x) * (y * y) := by
  rw [BB.mul_assoc, BB.mul_left_comm y x y, ← BB.mul_assoc]

private theorem sq_ratio_eq {u v c : BB} (hv : v ≠ 0) (heq : u * u = c * (v * v)) :
    (u * BB.inv v) * (u * BB.inv v) = c := by
  rw [bb_mul_sq_comm, heq, BB.mul_assoc, ← bb_mul_sq_comm, BB.mul_inv_cancel v hv, BB.mul_one, BB.mul_one]

private theorem norm1_ne_zero_of_isF2 {d : EF8} (hd : IsF2 d) (hne : d ≠ 0) :
    d.c0 * d.c0 - BB.W * (d.c4 * d.c4) ≠ 0 := by
  intro hz
  have heq : d.c0 * d.c0 = BB.W * (d.c4 * d.c4) := by
    calc d.c0 * d.c0 = (d.c0 * d.c0 - BB.W * (d.c4 * d.c4)) + BB.W * (d.c4 * d.c4) := by
            rw [BB.sub_eq_add_neg, BB.add_assoc, BB.add_comm (-(BB.W * (d.c4 * d.c4))),
              BB.add_neg_cancel, BB.add_zero]
      _ = BB.W * (d.c4 * d.c4) := by rw [hz, BB.zero_add]
  by_cases h4 : d.c4 = 0
  · rw [h4, BB.mul_zero, BB.mul_zero] at heq
    have h0 : d.c0 = 0 := by rcases BB.mul_eq_zero heq with h | h <;> exact h
    rcases hd with ⟨⟨h1, h3, h5, h7⟩, h2, h6⟩
    exact hne (ext h0 h1 h2 h3 h4 h5 h6 h7)
  · exact BB.w_non_residue (d.c0 * BB.inv d.c4) (sq_ratio_eq h4 heq)

private theorem isF2_mul {a b : EF8} (ha : IsF2 a) (hb : IsF2 b) : IsF2 (a * b) := by
  have hf4 : IsF4 (a * b) := isF4_mul ha.1 hb.1
  have hca : conj2 a = a := by
    rcases ha with ⟨⟨h1, h3, h5, h7⟩, h2, h6⟩
    exact ext rfl rfl (by change -a.c2 = a.c2; rw [h2, BB.neg_zero])
              (by change -a.c3 = a.c3; rw [h3, BB.neg_zero])
              rfl rfl (by change -a.c6 = a.c6; rw [h6, BB.neg_zero])
              (by change -a.c7 = a.c7; rw [h7, BB.neg_zero])
  have hcb : conj2 b = b := by
    rcases hb with ⟨⟨h1, h3, h5, h7⟩, h2, h6⟩
    exact ext rfl rfl (by change -b.c2 = b.c2; rw [h2, BB.neg_zero])
              (by change -b.c3 = b.c3; rw [h3, BB.neg_zero])
              rfl rfl (by change -b.c6 = b.c6; rw [h6, BB.neg_zero])
              (by change -b.c7 = b.c7; rw [h7, BB.neg_zero])
  have hfix : conj2 (a * b) = a * b := by rw [conj2_mul_isF4 ha.1, hca, hcb]
  exact ⟨hf4, BB.neg_eq_self_imp_zero (congrArg EF8.c2 hfix),
              BB.neg_eq_self_imp_zero (congrArg EF8.c6 hfix)⟩

private theorem diff_of_squares (u v : EF8) : (u + v) * (u - v) = u * u - v * v := by
  rw [sub_eq_add_neg, left_distrib, right_distrib, right_distrib, mul_neg, mul_neg,
    mul_comm v u, add_assoc, ← add_assoc (u * v) (-(u * v)), add_neg_cancel, zero_add,
    sub_eq_add_neg]

private theorem norm2_ne_zero_of_isF4 {b : EF8} (hb : IsF4 b) (hne : b ≠ 0) :
    b * conj2 b ≠ 0 := by
  intro hz
  let be : EF8 := ⟨b.c0, 0, 0, 0, b.c4, 0, 0, 0⟩
  let bo : EF8 := ⟨b.c2, 0, 0, 0, b.c6, 0, 0, 0⟩
  let x2 : EF8 := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
  let x4 : EF8 := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
  have hbe : IsF2 be := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  have hbo : IsF2 bo := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  have hx4 : IsF2 x4 := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  have hb_split : b = be + x2 * bo := by
    rcases hb with ⟨h1, h3, h5, h7⟩
    apply ext <;> simp only [be, bo, x2, mul_eq_mulDirect, mulDirect,
      add_c0, add_c1, add_c2, add_c3, add_c4, add_c5, add_c6, add_c7,
      h1, h3, h5, h7, BB.mul_zero, BB.zero_mul, BB.one_mul, BB.add_zero, BB.zero_add]
  have hcb_split : conj2 b = be - x2 * bo := by
    rcases hb with ⟨h1, h3, h5, h7⟩
    apply ext <;> simp only [be, bo, x2, conj2, mul_eq_mulDirect, mulDirect,
      sub_c0, sub_c1, sub_c2, sub_c3, sub_c4, sub_c5, sub_c6, sub_c7,
      h1, h3, h5, h7, BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.one_mul, BB.add_zero, BB.zero_add]
  have hx2sq : x2 * x2 = x4 := by
    apply ext <;> simp only [x2, x4, mul_eq_mulDirect, mulDirect,
      BB.mul_zero, BB.zero_mul, BB.one_mul, BB.add_zero, BB.zero_add]
  have hx2bo : (x2 * bo) * (x2 * bo) = x4 * (bo * bo) := by
    calc (x2 * bo) * (x2 * bo) = x2 * (bo * (x2 * bo)) := mul_assoc _ _ _
      _ = x2 * (x2 * (bo * bo)) := by rw [← mul_assoc bo x2, mul_comm bo x2, mul_assoc]
      _ = (x2 * x2) * (bo * bo) := (mul_assoc _ _ _).symm
      _ = x4 * (bo * bo) := by rw [hx2sq]
  have hdiff : be * be - x4 * (bo * bo) = 0 := by
    rw [← hx2bo, ← diff_of_squares be (x2 * bo), ← hb_split, ← hcb_split, hz]
  have heq : be * be = x4 * (bo * bo) := by
    calc be * be = (be * be - x4 * (bo * bo)) + x4 * (bo * bo) := by
            rw [sub_eq_add_neg, add_assoc, add_comm (-(x4 * (bo * bo))), add_neg_cancel, add_zero]
      _ = x4 * (bo * bo) := by rw [hdiff, zero_add]
  by_cases hbo0 : bo = 0
  · rw [hbo0, mul_zero, mul_zero] at heq
    have hbe0 : be = 0 := by
      by_cases h : be = 0
      · exact h
      · have hn := norm1_ne_zero_of_isF2 hbe h
        have hsqn : (be * be) * conj1 (be * be) = 0 := by rw [heq, zero_mul]
        rw [norm1_mul_isF2 hbe hbe, norm1_eq_embedBase hbe, ← embedBase_mul] at hsqn
        have hc0 : (be.c0 * be.c0 - BB.W * (be.c4 * be.c4)) *
            (be.c0 * be.c0 - BB.W * (be.c4 * be.c4)) = 0 := congrArg EF8.c0 hsqn
        rcases BB.mul_eq_zero hc0 with h0 | h0 <;> exact False.elim (hn h0)
    rw [hb_split, hbe0, hbo0, mul_zero, add_zero] at hne
    exact hne rfl
  · have hnorm_eq : (be * be) * conj1 (be * be) = (x4 * (bo * bo)) * conj1 (x4 * (bo * bo)) := by
      rw [heq]
    rw [norm1_mul_isF2 hbe hbe, norm1_mul_isF2 hx4 (isF2_mul hbo hbo),
      norm1_mul_isF2 hbo hbo, norm1_eq_embedBase hbe, norm1_eq_embedBase hbo,
      norm1_eq_embedBase hx4] at hnorm_eq
    have hx4_norm : x4.c0 * x4.c0 - BB.W * (x4.c4 * x4.c4) = -BB.W := by
      change (0 : BB) * 0 - BB.W * (1 * 1) = -BB.W
      rw [BB.zero_mul, BB.one_mul, BB.mul_one, BB.sub_eq_add_neg, BB.zero_add]
    rw [hx4_norm, ← embedBase_mul, ← embedBase_mul, ← embedBase_mul] at hnorm_eq
    have hc0 := embedBase_inj hnorm_eq
    have hno := norm1_ne_zero_of_isF2 hbo hbo0
    exact BB.neg_w_non_residue _ (sq_ratio_eq hno hc0)

private theorem norm4_ne_zero {a : EF8} (hne : a ≠ 0) : a * conj4 a ≠ 0 := by
  intro hz
  let ae : EF8 := ⟨a.c0, 0, a.c2, 0, a.c4, 0, a.c6, 0⟩
  let ao : EF8 := ⟨a.c1, 0, a.c3, 0, a.c5, 0, a.c7, 0⟩
  let x1 : EF8 := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
  let x2 : EF8 := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
  have hae : IsF4 ae := ⟨rfl, rfl, rfl, rfl⟩
  have hao : IsF4 ao := ⟨rfl, rfl, rfl, rfl⟩
  have hx2 : IsF4 x2 := ⟨rfl, rfl, rfl, rfl⟩
  have ha_split : a = ae + x1 * ao := by
    apply ext <;> simp only [ae, ao, x1, mul_eq_mulDirect, mulDirect,
      add_c0, add_c1, add_c2, add_c3, add_c4, add_c5, add_c6, add_c7,
      BB.mul_zero, BB.zero_mul, BB.one_mul, BB.add_zero, BB.zero_add]
  have hca_split : conj4 a = ae - x1 * ao := by
    apply ext <;> simp only [ae, ao, x1, conj4, mul_eq_mulDirect, mulDirect,
      sub_c0, sub_c1, sub_c2, sub_c3, sub_c4, sub_c5, sub_c6, sub_c7,
      BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.one_mul, BB.add_zero, BB.zero_add]
  have hx1sq : x1 * x1 = x2 := by
    apply ext <;> simp only [x1, x2, mul_eq_mulDirect, mulDirect,
      BB.mul_zero, BB.zero_mul, BB.one_mul, BB.add_zero, BB.zero_add]
  have hx1ao : (x1 * ao) * (x1 * ao) = x2 * (ao * ao) := by
    calc (x1 * ao) * (x1 * ao) = x1 * (ao * (x1 * ao)) := mul_assoc _ _ _
      _ = x1 * (x1 * (ao * ao)) := by rw [← mul_assoc ao x1, mul_comm ao x1, mul_assoc]
      _ = (x1 * x1) * (ao * ao) := (mul_assoc _ _ _).symm
      _ = x2 * (ao * ao) := by rw [hx1sq]
  have hdiff : ae * ae - x2 * (ao * ao) = 0 := by
    rw [← hx1ao, ← diff_of_squares ae (x1 * ao), ← ha_split, ← hca_split, hz]
  have heq : ae * ae = x2 * (ao * ao) := by
    calc ae * ae = (ae * ae - x2 * (ao * ao)) + x2 * (ao * ao) := by
            rw [sub_eq_add_neg, add_assoc, add_comm (-(x2 * (ao * ao))), add_neg_cancel, add_zero]
      _ = x2 * (ao * ao) := by rw [hdiff, zero_add]
  have hnorm2_mul : ∀ u v : EF8, IsF4 u → IsF4 v →
      (u * v) * conj2 (u * v) = (u * conj2 u) * (v * conj2 v) := by
    intro u v hu _
    rw [conj2_mul_isF4 hu]
    calc u * v * (conj2 u * conj2 v) = u * (v * (conj2 u * conj2 v)) := mul_assoc _ _ _
      _ = u * (conj2 u * (v * conj2 v)) := by rw [← mul_assoc v, mul_comm v (conj2 u), mul_assoc]
      _ = (u * conj2 u) * (v * conj2 v) := (mul_assoc _ _ _).symm
  by_cases hao0 : ao = 0
  · rw [hao0, mul_zero, mul_zero] at heq
    have hae0 : ae = 0 := by
      by_cases h : ae = 0
      · exact h
      · have hn2 := norm2_ne_zero_of_isF4 hae h
        have hsq2 : (ae * ae) * conj2 (ae * ae) = 0 := by rw [heq, zero_mul]
        rw [hnorm2_mul ae ae hae hae] at hsq2
        have hn1 := norm1_ne_zero_of_isF2 (norm2_isF2 hae) hn2
        have hsq1 : ((ae * conj2 ae) * (ae * conj2 ae)) * conj1 ((ae * conj2 ae) * (ae * conj2 ae)) = 0 := by
          rw [hsq2, zero_mul]
        rw [norm1_mul_isF2 (norm2_isF2 hae) (norm2_isF2 hae), norm1_eq_embedBase (norm2_isF2 hae),
          ← embedBase_mul] at hsq1
        have hc0 := congrArg EF8.c0 hsq1
        rcases BB.mul_eq_zero hc0 with h0 | h0 <;> exact False.elim (hn1 h0)
    rw [ha_split, hae0, hao0, mul_zero, add_zero] at hne
    exact hne rfl
  · have hn2_eq : (ae * ae) * conj2 (ae * ae) = (x2 * (ao * ao)) * conj2 (x2 * (ao * ao)) := by
      rw [heq]
    rw [hnorm2_mul ae ae hae hae, hnorm2_mul x2 (ao * ao) hx2 (isF4_mul hao hao),
      hnorm2_mul ao ao hao hao] at hn2_eq
    let de := ae * conj2 ae
    let do_ := ao * conj2 ao
    let dx2 := x2 * conj2 x2
    have hde : IsF2 de := norm2_isF2 hae
    have hdo : IsF2 do_ := norm2_isF2 hao
    have hdx2 : IsF2 dx2 := norm2_isF2 hx2
    have hn1_eq : (de * de) * conj1 (de * de) = (dx2 * (do_ * do_)) * conj1 (dx2 * (do_ * do_)) := by
      change ((ae * conj2 ae) * (ae * conj2 ae)) * conj1 ((ae * conj2 ae) * (ae * conj2 ae)) = _
      rw [hn2_eq]
    rw [norm1_mul_isF2 hde hde, norm1_mul_isF2 hdx2 (isF2_mul hdo hdo),
      norm1_mul_isF2 hdo hdo, norm1_eq_embedBase hde, norm1_eq_embedBase hdo,
      norm1_eq_embedBase hdx2] at hn1_eq
    have hdx2_norm : dx2.c0 * dx2.c0 - BB.W * (dx2.c4 * dx2.c4) = -BB.W := by
      have hdx2_val : dx2 = ⟨0, 0, 0, 0, -1, 0, 0, 0⟩ := by
        apply ext <;> simp only [dx2, x2, conj2, mul_eq_mulDirect, mulDirect,
          BB.neg_zero, BB.mul_zero, BB.zero_mul, BB.one_mul, BB.add_zero, BB.zero_add]
      rw [hdx2_val]
      decide
    rw [hdx2_norm, ← embedBase_mul, ← embedBase_mul, ← embedBase_mul] at hn1_eq
    have hc0 := embedBase_inj hn1_eq
    have hno := norm1_ne_zero_of_isF2 hdo (norm2_ne_zero_of_isF4 hao hao0)
    exact BB.neg_w_non_residue _ (sq_ratio_eq hno hc0)

/-- Field norm N_{EF8 / F_p}(a) computed via the 3-level quadratic tower. -/
def norm (a : EF8) : BB :=
  let n1 := a * conj4 a
  let n2 := n1 * conj2 n1
  n2.c0 * n2.c0 - BB.W * (n2.c4 * n2.c4)

/-- Exact multiplicative inverse in EF8 (returns 0 on 0). -/
def inv (a : EF8) : EF8 :=
  let n1 := a * conj4 a
  let n2 := n1 * conj2 n1
  let n := n2.c0 * n2.c0 - BB.W * (n2.c4 * n2.c4)
  scalarMul (BB.inv n) (conj4 a * (conj2 n1 * conj1 n2))

theorem norm_ne_zero {a : EF8} (ha : a ≠ 0) : norm a ≠ 0 := by
  have hn1 : a * conj4 a ≠ 0 := norm4_ne_zero ha
  have hf4 : IsF4 (a * conj4 a) := norm4_isF4 a
  have hn2 : (a * conj4 a) * conj2 (a * conj4 a) ≠ 0 := norm2_ne_zero_of_isF4 hf4 hn1
  have hf2 : IsF2 ((a * conj4 a) * conj2 (a * conj4 a)) := norm2_isF2 hf4
  exact norm1_ne_zero_of_isF2 hf2 hn2

theorem mul_inv_cancel (a : EF8) (ha : a ≠ 0) : a * inv a = 1 := by
  unfold inv
  dsimp only
  let n1 := a * conj4 a
  let n2 := n1 * conj2 n1
  let n := n2.c0 * n2.c0 - BB.W * (n2.c4 * n2.c4)
  have hf2 : IsF2 n2 := norm2_isF2 (norm4_isF4 a)
  have hprod : a * (conj4 a * (conj2 n1 * conj1 n2)) = embedBase n := by
    calc a * (conj4 a * (conj2 n1 * conj1 n2))
        = (a * conj4 a) * (conj2 n1 * conj1 n2) := (mul_assoc _ _ _).symm
      _ = (n1 * conj2 n1) * conj1 n2 := (mul_assoc n1 (conj2 n1) (conj1 n2)).symm
      _ = n2 * conj1 n2 := rfl
      _ = embedBase n := norm1_eq_embedBase hf2
  change a * scalarMul (BB.inv n) (conj4 a * (conj2 n1 * conj1 n2)) = 1
  rw [mul_scalarMul, hprod, embedBase_eq_scalarMul, ← scalarMul_assoc,
    BB.inv_mul_cancel n (norm_ne_zero ha), one_scalarMul]

theorem inv_mul_cancel (a : EF8) (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm]; exact mul_inv_cancel a ha

theorem mul_eq_zero {a b : EF8} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    calc b = (inv a * a) * b := by rw [inv_mul_cancel a ha, one_mul]
      _ = inv a * (a * b) := mul_assoc _ _ _
      _ = 0 := by rw [h, mul_zero]

/-! ### Exact challenge space lower & upper bounds -/

theorem challengeSpace_gt_2_247 : BABYBEAR_ORDER ^ EXTENSION_DEGREE > 2 ^ CHALLENGE_FIELD_BITS := by
  decide

theorem challengeSpace_lt_2_248 : BABYBEAR_ORDER ^ EXTENSION_DEGREE < 2 ^ (CHALLENGE_FIELD_BITS + 1) := by
  decide

end EF8

#print axioms EF8.add_comm
#print axioms EF8.add_assoc
#print axioms EF8.add_neg_cancel
#print axioms EF8.mul_comm
#print axioms EF8.mul_assoc
#print axioms EF8.left_distrib
#print axioms EF8.right_distrib
#print axioms EF8.mul_one
#print axioms EF8.mul_eq_mulDirect
#print axioms EF8.embedBase_add
#print axioms EF8.embedBase_mul
#print axioms EF8.embedBase_inj
#print axioms EF8.norm_ne_zero
#print axioms EF8.mul_inv_cancel
#print axioms EF8.mul_eq_zero
#print axioms EF8.challengeSpace_gt_2_247
#print axioms EF8.challengeSpace_lt_2_248

end Ghost.StarkMath
