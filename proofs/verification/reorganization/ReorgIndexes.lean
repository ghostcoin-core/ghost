import ReorgAnchor

namespace Ghost.Reorganization
open HeadPublication

theorem txIff (bs : List Block) (t : Nat) :
    t ∈ txs bs ↔ ∃ b ∈ bs, t ∈ b.transactions := by simp [txs]

theorem differenceIff (a b : List Nat) (t : Nat) :
    t ∈ difference a b ↔ t ∈ a ∧ t ∉ b := by simp [difference]

theorem droppedOnly (p : Plan) (t : Nat) :
    t ∈ deletion p ↔ (∃ b ∈ p.dropped, t ∈ b.transactions) ∧
      (∀ b ∈ p.added.tail, t ∉ b.transactions) := by
  simp [deletion, differenceIff, txIff, intermediate]

theorem stableOrder (a b : List Nat) : (difference a b).Sublist a :=
  List.filter_sublist

theorem seenAgain (p : Plan) (b : Block) (added : b ∈ p.added.tail)
    (t : Nat) (contains : t ∈ b.transactions) : t ∉ deletion p := by
  intro gone
  exact ((droppedOnly p t).mp gone).2 b added contains

-- Enumerate the observed descriptor keys with the same word increment
-- as the node. The first zero ends the scan, even if later reads would
-- have found additional markers.
theorem untilGap (start : Nat) (present rest : List Nat) (dense : 0 ∉ present) :
    prune (start % (2^64)) (present ++ 0 :: rest) =
    (List.range' start present.length).map (fun i => i % (2^64)) := by
  induction present generalizing start with
  | nil => simp [prune]
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at dense
    have neq := Ne.symm dense.1
    rw [List.cons_append, prune, if_neg (by simpa using neq), List.length_cons,
        List.range'_succ, List.map_cons, Nat.mod_add_mod]
    rw [ih _ dense.2]

theorem noWrap (start : Nat) (present rest : List Nat) (dense : 0 ∉ present)
    (bound : start + present.length ≤ 2^64) :
    prune (start % (2^64)) (present ++ 0 :: rest) = List.range' start present.length := by
  rw [untilGap _ _ _ dense]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro i hi
  obtain ⟨k,lt,rfl⟩ := List.mem_range'.mp hi
  exact Nat.mod_eq_of_lt (by simp; omega)

theorem cleanupRange (p : Plan) (present rest : List Nat) (dense : 0 ∉ present)
    (bound : cutoff p + 1 + present.length < 2^64) (n : Nat) :
    n ∈ obsolete p (present ++ 0 :: rest) ↔ cutoff p < n ∧ n ≤ cutoff p + present.length := by
  rw [obsolete, noWrap _ _ _ dense (Nat.le_of_lt bound), List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨k,lt,rfl⟩
    omega
  · rintro ⟨lo,hi⟩
    exact ⟨n - (cutoff p + 1),by omega,by omega⟩

theorem belowAnchor (p : Plan) (present rest : List Nat) (dense : 0 ∉ present)
    (bound : cutoff p + 1 + present.length < 2^64) (n : Nat) (kept : n ≤ cutoff p) :
    n ∉ obsolete p (present ++ 0 :: rest) := by
  rw [cleanupRange _ _ _ dense bound n]
  omega

theorem wrapFirst (x : Nat) : prune ((2^64 - 1 + 1) % (2^64)) [1,0,x] = [0] := by rfl

end Ghost.Reorganization

#print axioms Ghost.Reorganization.txIff
#print axioms Ghost.Reorganization.differenceIff
#print axioms Ghost.Reorganization.droppedOnly
#print axioms Ghost.Reorganization.stableOrder
#print axioms Ghost.Reorganization.seenAgain
#print axioms Ghost.Reorganization.untilGap
#print axioms Ghost.Reorganization.noWrap
#print axioms Ghost.Reorganization.cleanupRange
#print axioms Ghost.Reorganization.belowAnchor
#print axioms Ghost.Reorganization.wrapFirst
