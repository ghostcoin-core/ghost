import PrivateAmounts

namespace Ghost.DataFlow

open Ghost.Opening (nodeReserve)
open Ghost.NoteStock (Book Note Sound takeNote deposit)

-- File labels are independent of the coin labels, even for a shared payer.
-- A file that leaves the live set has no change append.
inductive Move where
  | skip
  | add (label : Nat)
  | consume (label marker : Nat)
  deriving DecidableEq, Repr

def Move.received : Move → Nat
  | .add _ => nodeReserve
  | _ => 0

def Move.released : Move → Nat
  | .consume .. => nodeReserve
  | _ => 0

def reserveOf (b : Book) := b.live.length * nodeReserve

def remove (b : Book) (i k : Nat) (rest : List Note) : Book :=
  ⟨rest, b.issued, i :: b.used, k :: b.markers⟩

def update (b : Book) : Move → Option Book
  | .skip => some b
  | .add i => if i ∉ b.issued then some (deposit b ⟨i,nodeReserve⟩) else none
  | .consume i k =>
    match takeNote i b.live with
    | none => none
    | some (_,rest) => if k ∉ b.markers then some (remove b i k rest) else none

variable {b c : Book} {i k : Nat} {m : Move}

theorem removed (yes : update b (.consume i k) = some c) :
    ∃ n rest, takeNote i b.live = some (n,rest) ∧ k ∉ b.markers ∧ c = remove b i k rest := by
  rw [update] at yes
  split at yes
  · contradiction
  next n rest pick =>
    split at yes
    next unseen => cases yes; exact ⟨n,rest,pick,unseen,rfl⟩
    · contradiction

theorem spent (yes : update b (.consume i k) = some c) :
    i ∈ c.used ∧ k ∈ c.markers ∧ c.issued = b.issued ∧
    b.live.length = c.live.length + 1 := by
  obtain ⟨n,rest,pick,_,rfl⟩ := removed yes
  exact ⟨.head _, .head _, rfl, (NoteStock.extracted pick).2.length_eq⟩

theorem cannotRepeat (ok : Sound b) (old : i ∈ b.used ∨ k ∈ b.markers) :
    update b (.consume i k) = none := by
  cases yes : update b (.consume i k) with
  | none => rfl
  | some c =>
    obtain ⟨n,rest,pick,new,_⟩ := removed yes
    rcases old with known | known
    · rw [NoteStock.noReuse ok known] at pick
      contradiction
    · exact False.elim (new known)

structure FileStep (b c : Book) (m : Move) : Prop where
  valid : Sound c
  exactValue : reserveOf b + m.received = reserveOf c + m.released
  retained : ∀ x, x ∈ b.used → x ∈ c.used
  remembered : ∀ x, x ∈ b.markers → x ∈ c.markers
  earlier : ∀ x, x ∈ b.issued → x ∈ c.issued

theorem transition (ok : Sound b) (yes : update b m = some c) : FileStep b c m := by
  cases m with
  | skip => cases yes; exact ⟨ok,rfl,fun _ h => h,fun _ h => h,fun _ h => h⟩
  | add i =>
    rw [update] at yes
    split at yes
    next fresh =>
      cases yes
      refine ⟨NoteStock.soundDeposit ok fresh,?_,fun _ h => h,fun _ h => h,
        fun _ h => .tail _ h⟩
      simp only [reserveOf,deposit,List.length_cons,Nat.succ_mul,Move.received,
        Move.released,Nat.add_zero]
    · contradiction
  | consume i k =>
    have len := (spent yes).2.2.2
    obtain ⟨n,rest,pick,unseen,rfl⟩ := removed yes
    obtain ⟨key,perm⟩ := NoteStock.extracted pick
    refine ⟨⟨?_,ok.distinct,List.nodup_cons.mpr ⟨unseen,ok.unique⟩,
      congrArg Nat.succ ok.counted⟩,?_,fun _ h => .tail _ h,fun _ h => .tail _ h,
      fun _ h => h⟩
    · apply ok.partitioned.trans
      apply ((perm.map Note.label).append_right b.used).trans
      rw [List.map_cons,key,List.cons_append]
      exact List.perm_middle.symm
    · simp only [reserveOf,len,Nat.succ_mul,Move.received,Move.released,Nat.add_zero]

#print axioms removed
#print axioms spent
#print axioms cannotRepeat
#print axioms transition

end Ghost.DataFlow
