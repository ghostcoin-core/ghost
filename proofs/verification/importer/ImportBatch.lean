import ImportPublish

namespace Ghost.Import

-- Each entry carries observations at its position in the ordinary public
-- import loop. A successful side write also advances the iterator.
structure Block where
  input : Candidate
  writer : Publication.Input

def Block.fresh (b : Block) : Candidate := {b.input with setHead := true}

inductive Failure where
  | gate (why : Stop)
  | persist (why : Publication.Failure)
  deriving DecidableEq

def attempt (b : Block) : Except Failure Publication.Status :=
  match nodeImport b.fresh with
  | .stop s => .error (.gate s)
  | .write _ out =>
    let r := Publication.writeBlockAndSetHead (forward b.writer out)
    match r.error with
    | some e => .error (.persist e)
    | none => .ok r.status

def succeeds (b : Block) : Prop :=
  accepted b.fresh ∧ (Publication.canonical b.writer ∨ Publication.side b.writer)

theorem stepIff (b : Block) :
    (∃ s, attempt b = .ok s) ↔ succeeds b := by
  cases e : nodeImport b.fresh with
  | stop why =>
    have bad := (noWrite b.fresh).mp ⟨why,e⟩
    simp [attempt, e, succeeds, bad]
  | write head o =>
    have ok := ((writeIff _ _ _).mp e).1
    have h := Publication.successIff (forward b.writer o)
    change _ ↔ Publication.canonical b.writer ∨ Publication.side b.writer at h
    rw [succeeds, and_iff_right ok, ← h, attempt, e]
    cases hErr : (Publication.writeBlockAndSetHead (forward b.writer o)).error <;> simp [hErr]

-- Count fully successful calls. The failing call can itself have made
-- storage writes before an error, so this is not an atomic rollback claim.
structure Prefix where
  written : List Publication.Status
  failure : Option Failure
  deriving DecidableEq

def batch : List Block → Prefix
  | [] => ⟨[], none⟩
  | b :: bs =>
    match attempt b with
    | .error why => ⟨[], some why⟩
    | .ok s =>
      let rest := batch bs
      ⟨s :: rest.written, rest.failure⟩

theorem succeedsIff (bs : List Block) :
    (batch bs).failure = none ↔ ∀ b ∈ bs, succeeds b := by
  induction bs with
  | nil => simp [batch]
  | cons b bs ih =>
    cases e : attempt b with
    | error why =>
      have h : ¬succeeds b := by rw [← stepIff, e]; simp
      simp [batch, e, h]
    | ok s =>
      have h := (stepIff _).mp ⟨s,e⟩
      simp [batch, e, h, ih]

theorem fullCount (bs : List Block) :
    (batch bs).written.length = bs.length ↔ (batch bs).failure = none := by
  induction bs with
  | nil => simp [batch]
  | cons b bs ih => cases e : attempt b <;> simp [batch,e,ih]

theorem extend (xs ys : List Block) (passed : (batch xs).failure = none) :
    batch (xs ++ ys) = ⟨(batch xs).written ++ (batch ys).written, (batch ys).failure⟩ := by
  induction xs with
  | nil => simp [batch]
  | cons b bs ih =>
    cases e : attempt b with
    | error => simp [batch,e] at passed
    | ok s =>
      simp only [batch,e] at passed
      simp [batch,e,ih passed]

theorem firstFailure (xs ys : List Block) (b : Block) (why : Failure)
    (passed : ∀ v ∈ xs, succeeds v) (bad : attempt b = .error why) :
    batch (xs ++ b :: ys) = ⟨(batch xs).written, some why⟩ ∧
    (batch (xs ++ b :: ys)).written.length = xs.length := by
  have ok := (succeedsIff _).mpr passed
  rw [extend _ _ ok]
  simp [batch,bad,(fullCount _).mpr ok]

theorem acceptedPrefix (bs : List Block) :
    ∃ front rest, bs = front ++ rest ∧
      (∀ b ∈ front, succeeds b) ∧ (batch bs).written.length = front.length ∧
      (rest = [] ∨ ∃ b more, rest = b :: more ∧ ¬succeeds b) := by
  induction bs with
  | nil => exact ⟨[],[],rfl,by simp,rfl,.inl rfl⟩
  | cons b bs ih =>
    cases e : attempt b with
    | error why =>
      have h : ¬succeeds b := by rw [← stepIff, e]; simp
      exact ⟨[],b::bs,rfl,by simp,by simp [batch,e],.inr ⟨b,bs,rfl,h⟩⟩
    | ok s =>
      obtain ⟨front,rest,cat,passed,count,tail⟩ := ih
      exact ⟨b::front,rest,by simp [cat],by simp only [List.forall_mem_cons]; exact ⟨(stepIff _).mp ⟨s,e⟩,passed⟩,
        by simp [batch,e,count],tail⟩

end Ghost.Import

#print axioms Ghost.Import.stepIff
#print axioms Ghost.Import.succeedsIff
#print axioms Ghost.Import.fullCount
#print axioms Ghost.Import.extend
#print axioms Ghost.Import.firstFailure
#print axioms Ghost.Import.acceptedPrefix
