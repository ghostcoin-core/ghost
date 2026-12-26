import PrivateBranch

namespace Ghost.PrivateSettlement

open Ghost.Opening (Holder gasCoin)
open Ghost.NoteStock (Book Note Change)

structure Bounded (q : Snapshot) : Prop where
  coins : ∀ n ∈ q.book.live, n.amount < 2^96
  prices : ∀ b ∈ q.bases, b < 2^128

variable {xs : List Holder} {p : Quote.Parent} {rs : List Row}
  {q u : Snapshot} {r : Row} {w : Withdrawal}

theorem originBounds (fit : p.base < 2^128) : Bounded (initial p) := by
  constructor
  · simp [initial,NoteStock.empty]
  · simpa [initial]

theorem boundedCommit {who nonce label o usage}
    (ok : admissible xs q r (.commit who nonce label o usage)) :
    0 < o.value ∧ o.value < 2^96 := ok.2.2.2.2.2.2.2.2

theorem boundedInput {c : Book} (small : Bounded q)
    (h : NoteStock.edit q.book w.changeOp = some c) :
    w.out + w.fee + w.change.amount < 2^96 ∧
    ∀ n ∈ c.live, n.amount < 2^96 := by
  obtain ⟨n,rest,chosen,_,_,eq,rfl⟩ := NoteStock.accepted h
  have same := (NoteStock.extracted chosen).2
  have first := small.coins n (same.mem_iff.mpr (.head _))
  have total := eq ▸ first
  refine ⟨total,?_⟩
  intro m mem
  change m ∈ w.change :: rest at mem
  rcases List.mem_cons.mp mem with rfl | tail
  · omega
  · exact small.coins m (same.mem_iff.mpr (.tail _ tail))

theorem Bounded.next (small : Bounded q) (yes : step xs q r = some u) : Bounded u := by
  obtain ⟨⟨_,_,safe,fee,ok⟩,action,next⟩ := admitted yes
  constructor
  · generalize r.job = j at ok action
    cases j with
    | quiet =>
      have eq : q.book = u.book := Option.some.inj action
      rw [← eq]
      exact small.coins
    | commit who nonce label o usage =>
      rw [delta,NoteStock.edit] at action
      split at action
      · rw [← Option.some.inj action]
        exact List.forall_mem_cons.mpr ⟨(boundedCommit ok).2,small.coins⟩
      · contradiction
    | reveal w => exact (boundedInput small action).2
  · rw [next]
    intro b mem
    rcases List.mem_append.mp mem with earlier | here
    · exact small.prices b earlier
    · rw [List.mem_singleton.mp here,fee]
      exact safe.2.2.2

theorem Bounded.series (small : Bounded q) (ok : execute xs q rs = some u) : Bounded u := by
  induction rs generalizing q with
  | nil => cases ok; exact small
  | cons r rs ih =>
    rw [execute] at ok
    cases h : step xs q r with
    | none => simp [h] at ok
    | some t =>
      rw [h] at ok
      exact ih (small.next h) ok

theorem Bounded.reference (small : Bounded q) (base : r.base < 2^128) (n : Nat) :
    current q r n < 2^128 := by
  unfold current
  cases h : (q.bases ++ [r.base])[n]? with
  | none => decide
  | some b =>
    rcases List.mem_append.mp (List.mem_of_getElem? h) with before | here
    · exact small.prices _ before
    · rw [List.mem_singleton.mp here]; exact base

theorem quoteFits {ref : Nat} (fit : ref < 2^128) :
    Bundle.charge ref gasCoin < Bundle.modulus := by
  have small : Bundle.price ref ≤ 2^130 := by unfold Bundle.price; omega
  have unit : Bundle.basePart ref gasCoin ≤ gasCoin * 2^130 :=
    Nat.mul_le_mul_left _ small
  have allowance (b : Nat) : Bundle.nominal b ≤ b + 1 := by
    unfold Bundle.nominal
    split <;> omega
  have tip : Bundle.nominal (Bundle.basePart ref gasCoin) ≤ gasCoin * 2^130 + 1 :=
    Nat.le_trans (allowance _) (Nat.add_le_add unit (Nat.le_refl 1))
  have upper := Nat.add_le_add unit tip
  exact Nat.lt_of_le_of_lt upper (by decide +kernel)

theorem acceptedByNode (small : Bounded q) (yes : step xs q r = some u)
    (reveal : r.job = .reveal w) :
    Quote.nodeAccepts (current q r) q.bases.length gasCoin w.fee r.base ∧
      w.out < 2^96 ∧ w.fee < 2^96 ∧ w.change.amount < 2^96 := by
  obtain ⟨⟨_,_,safe,base,ok⟩,visit,_⟩ := admitted yes
  rw [reveal] at ok visit
  have total := (boundedInput (w := w) small visit).1
  have fit : r.base < 2^128 := by rw [base]; exact safe.2.2.2
  have price := quoteFits (small.reference fit (Bundle.windowStart q.bases.length))
  refine ⟨boundedQuote ok price ?_,by omega,by omega,by omega⟩
  unfold Bundle.modulus
  omega

#print axioms originBounds
#print axioms boundedCommit
#print axioms boundedInput
#print axioms Bounded.next
#print axioms Bounded.series
#print axioms Bounded.reference
#print axioms quoteFits
#print axioms acceptedByNode

end Ghost.PrivateSettlement
