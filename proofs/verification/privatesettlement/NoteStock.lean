import Std

namespace Ghost.NoteStock

-- Labels refer to supplied openings, not to public identities of the senders.
-- Zero-valued change is still a distinct append in this profile.
structure Note where
  label : Nat
  amount : Nat
  deriving DecidableEq, Repr

structure Book where
  live : List Note
  issued : List Nat
  used : List Nat
  markers : List Nat
  deriving DecidableEq, Repr

def empty : Book := ⟨[], [], [], []⟩

def balance (ns : List Note) : Nat := (ns.map Note.amount).sum

def inventory (b : Book) := b.live.map Note.label ++ b.used

structure Sound (b : Book) : Prop where
  partitioned : b.issued.Perm (inventory b)
  distinct : b.issued.Nodup
  unique : b.markers.Nodup
  counted : b.used.length = b.markers.length

theorem origin : Sound empty := ⟨.nil, .nil, .nil, rfl⟩

variable {b : Book} {i k : Nat} {n r : Note} {ns rest : List Note}

theorem separated (ok : Sound b) : (inventory b).Nodup :=
  ok.partitioned.nodup_iff.mp ok.distinct

theorem liveUnique (ok : Sound b) : (b.live.map Note.label).Nodup :=
  (List.nodup_append.mp (separated ok)).1

theorem usedUnique (ok : Sound b) : b.used.Nodup :=
  (List.nodup_append.mp (separated ok)).2.1

theorem absent (ok : Sound b) (spent : i ∈ b.used) : i ∉ b.live.map Note.label := by
  intro live
  exact (List.nodup_append.mp (separated ok)).2.2 i live i spent rfl

theorem sizes (ok : Sound b) :
    b.issued.length = b.live.length + b.markers.length := by
  simpa [inventory, ok.counted] using ok.partitioned.length_eq

def takeNote (i : Nat) : List Note → Option (Note × List Note)
  | [] => none
  | n :: ns =>
    if n.label = i then some (n, ns)
    else (takeNote i ns).map fun (m, ms) => (m, n :: ms)

theorem extracted (pick : takeNote i ns = some (n,rest)) :
    n.label = i ∧ ns.Perm (n :: rest) := by
  induction ns generalizing rest with
  | nil => simp [takeNote] at pick
  | cons x xs ih =>
    rw [takeNote] at pick
    split at pick
    · cases pick
      exact ⟨by assumption,.refl _⟩
    · cases e : takeNote i xs with
      | none => simp [e] at pick
      | some pair =>
        rcases pair with ⟨m, ms⟩
        simp only [e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at pick
        rcases pick with ⟨rfl,rfl⟩
        obtain ⟨key,perm⟩ := ih e
        exact ⟨key,(perm.cons x).trans (.swap m x ms)⟩

theorem preserves {xs ys : List Note} (p : xs.Perm ys) :
    balance xs = balance ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [balance,List.map_cons,List.sum_cons] at *; omega
  | swap => simp only [balance,List.map_cons,List.sum_cons]; omega
  | trans _ _ left right => exact left.trans right

theorem ends (pick : takeNote i ns = some (n,rest)) :
    i ∈ ns.map Note.label ∧ balance ns = n.amount + balance rest := by
  obtain ⟨id, perm⟩ := extracted pick
  constructor
  · rw [← id]
    exact (perm.map Note.label).mem_iff.mpr (by simp)
  · simpa [balance] using preserves perm

theorem missing (off : i ∉ ns.map Note.label) : takeNote i ns = none := by
  cases eq : takeNote i ns with
  | none => rfl
  | some pair =>
    rcases pair with ⟨m, ms⟩
    exact False.elim (off (ends eq).1)

theorem noReuse (ok : Sound b) (spent : i ∈ b.used) :
    takeNote i b.live = none := missing (absent ok spent)

def deposit (b : Book) (n : Note) : Book :=
  {b with live := n :: b.live, issued := n.label :: b.issued}

def replace (b : Book) (i k : Nat) (r : Note) (rest : List Note) : Book :=
  ⟨r :: rest, r.label :: b.issued, i :: b.used, k :: b.markers⟩

theorem soundDeposit (ok : Sound b) (fresh : n.label ∉ b.issued) :
    Sound (deposit b n) :=
  ⟨ok.partitioned.cons _, List.nodup_cons.mpr ⟨fresh,ok.distinct⟩, ok.unique, ok.counted⟩

theorem soundReplace (ok : Sound b) (pick : takeNote i b.live = some (n,rest))
    (fresh : r.label ∉ b.issued) (unseen : k ∉ b.markers) :
    Sound (replace b i k r rest) := by
  obtain ⟨key,perm⟩ := extracted pick
  refine ⟨?_, List.nodup_cons.mpr ⟨fresh,ok.distinct⟩,
    List.nodup_cons.mpr ⟨unseen,ok.unique⟩, congrArg Nat.succ ok.counted⟩
  apply List.Perm.cons
  apply ok.partitioned.trans
  apply ((perm.map Note.label).append_right b.used).trans
  rw [List.map_cons, key, List.cons_append]
  exact List.perm_middle.symm

#print axioms origin
#print axioms separated
#print axioms liveUnique
#print axioms usedUnique
#print axioms absent
#print axioms sizes
#print axioms extracted
#print axioms preserves
#print axioms ends
#print axioms missing
#print axioms noReuse
#print axioms soundDeposit
#print axioms soundReplace

end Ghost.NoteStock
