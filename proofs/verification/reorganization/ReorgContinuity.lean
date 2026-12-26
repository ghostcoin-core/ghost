import ReorgEffects

namespace Ghost.Reorganization
open HeadPublication

-- The read scan must include a terminating zero before unsigned wrap.
-- A gap limits all conclusions about cleanup to the observed run.
structure Span (p : Plan) (tip : Block) (occupied : List Nat) : Prop where
  earlier : heights (intermediate p) =
    List.range' (p.anchor.head.number + 1) (p.added.length - 1)
  cut : cutoff p = p.anchor.head.number + (p.added.length - 1)
  final : tip.head.number = cutoff p + 1
  dense : 0 ∉ occupied
  bounded : cutoff p + 1 + occupied.length < 2^64

theorem fromWalk (parent : Nat → Nat) (a b : Block) (xs ys : List Block)
    (old : linked parent (a :: xs)) (new : linked parent (b :: ys))
    (p : Plan) (found : walk (a :: xs) (b :: ys) = .ok p)
    (changed : p.added ≠ []) (occupied : List Nat) (dense : 0 ∉ occupied)
    (bound : b.head.number + occupied.length < 2^64) :
    Span p b occupied := by
  have n := (distances parent a b xs ys old new p found).2.1
  obtain ⟨_,h,c⟩ := newNumbers parent a b xs ys old new p found
  have pos : 0 < p.added.length := by cases h : p.added <;> simp_all
  exact ⟨h,c,by omega,dense,by omega⟩

theorem uniqueHeights (p : Plan) (tip : Block) (occupied : List Nat)
    (span : Span p tip occupied) : (heights (intermediate p)).Nodup := by
  rw [span.earlier]
  exact List.nodup_range'

theorem markerBounds (p : Plan) (tip : Block) (occupied : List Nat)
    (span : Span p tip occupied) (n : Nat) :
    n ∈ heights (intermediate p) ↔ p.anchor.head.number < n ∧ n ≤ cutoff p := by
  rw [span.earlier, List.mem_range', span.cut]
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨x,h,rfl⟩
    omega
  · rintro ⟨a,b⟩
    exact ⟨n - (p.anchor.head.number + 1), by omega, by omega⟩

theorem baseKept (i : Block → Index) (s : Store) (p : Plan) (tip : Block)
    (occupied rest : List Nat) (span : Span p tip occupied)
    (n : Nat) (low : n ≤ p.anchor.head.number) :
    publish i s p (occupied ++ 0 :: rest) tip (.canonical n) = s (.canonical n) := by
  have h := span.cut
  have f := span.final
  have unmodified : n ∉ heights (intermediate p) :=
    fun mem => Nat.not_lt_of_ge low ((markerBounds _ _ _ span n).mp mem).1
  rw [finalMarker, if_neg (by omega), if_neg (belowAnchor _ _ _ span.dense span.bounded n
    (by omega)), outside _ _ _ _ unmodified]

theorem pastTip (i : Block → Index) (s : Store) (p : Plan) (tip : Block)
    (occupied rest : List Nat) (span : Span p tip occupied)
    (n : Nat) (later : tip.head.number < n) (seen : n ≤ cutoff p + occupied.length) :
    publish i s p (occupied ++ 0 :: rest) tip (.canonical n) = [] := by
  have f := span.final
  have cleared := (cleanupRange _ _ rest span.dense span.bounded n).mpr ⟨by omega,seen⟩
  rw [finalMarker, if_neg (by omega), if_pos cleared]

theorem currentMarker (i : Block → Index) (s : Store) (p : Plan) (tip : Block)
    (reads : List Nat) :
    publish i s p reads tip (.canonical tip.head.number) = fixed 32 tip.head.hash := by
  simp [finalMarker]

theorem beforeTip (i : Block → Index) (s : Store) (p : Plan) (tip : Block)
    (occupied rest : List Nat) (span : Span p tip occupied)
    (b : Block) (member : b ∈ intermediate p) :
    publish i s p (occupied ++ 0 :: rest) tip (.canonical b.head.number) =
      fixed 32 b.head.hash := by
  have f := span.final
  have n := ((markerBounds _ _ _ span b.head.number).mp
    (List.mem_map_of_mem (f := fun x : Block => x.head.number) member)).2
  rw [finalMarker, if_neg (by omega), if_neg (belowAnchor _ _ _ span.dense span.bounded _ n)]
  obtain ⟨before,after,h⟩ := List.append_of_mem member
  have distinct := uniqueHeights _ _ _ span
  rw [h] at distinct ⊢
  simp only [heights, List.map_append, List.map_cons] at distinct
  exact lastMarker _ _ _ _ b (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1

theorem beforeTransaction (i : Block → Index) (s : Store) (p : Plan) (tip : Block)
    (reads : List Nat) (b : Block) (before after : List Block)
    (order : intermediate p = before ++ b :: after)
    (t : Nat) (inside : t ∈ b.transactions) (last : t ∉ txs after)
    (notFinal : t ∉ tip.transactions) :
    publish i s p reads tip (.tx t) = minimal b.head.number := by
  have mem : b ∈ intermediate p := by simp [order]
  have keep := seenAgain _ _ (by simpa [intermediate] using mem : b ∈ p.added.tail) _ inside
  rw [finalTx, if_neg notFinal, if_neg keep, order]
  exact lastTransaction _ _ _ _ b _ inside last

theorem beforeRead (i : Block → Index) (s : Store) (p : Plan) (tip : Block)
    (occupied rest : List Nat) (span : Span p tip occupied)
    (b : Block) (before after : List Block) (order : intermediate p = before ++ b :: after)
    (t : Nat) (inside : t ∈ b.transactions) (last : t ∉ txs after)
    (notFinal : t ∉ tip.transactions) (valid : Valid b) (present : b.head.hash ≠ 0)
    (d : Content) (ancient : Nat → Option Bytes) (legacy : Bytes → Option Nat)
    (live : ancient b.head.number = some []) (body : Nat)
    (loaded : d.body b.head.hash b.head.number = some body)
    (contents : d.transactions body = b.transactions) :
    readTransaction (publish i s p (occupied ++ 0 :: rest) tip) d ancient legacy t =
      some ⟨b.head.hash, b.head.number, b.transactions.idxOf t⟩ := by
  have mem : b ∈ intermediate p := by simp [order]
  have lo := ((markerBounds _ _ _ span b.head.number).mp
    (List.mem_map_of_mem (f := fun x : Block => x.head.number) mem)).1
  have pos : b.head.number ≠ 0 := by omega
  have mark := beforeTip i s _ _ _ rest span b mem
  have location := beforeTransaction i s _ _ (occupied ++ 0 :: rest) b _ _ order _ inside last notFinal
  obtain ⟨val, size⟩ := minimalWord _ valid.1
  have short : (minimal b.head.number).length < 32 := by omega
  simp [readTransaction, txHeight, location, minimumNonempty _ valid.1, pos, short, val,
    Nat.mod_eq_of_lt valid.1, canonical, live, mark, decodeHash _ valid.2.1, present, loaded, contents, inside]

end Ghost.Reorganization

#print axioms Ghost.Reorganization.fromWalk
#print axioms Ghost.Reorganization.uniqueHeights
#print axioms Ghost.Reorganization.markerBounds
#print axioms Ghost.Reorganization.baseKept
#print axioms Ghost.Reorganization.pastTip
#print axioms Ghost.Reorganization.currentMarker
#print axioms Ghost.Reorganization.beforeTip
#print axioms Ghost.Reorganization.beforeTransaction
#print axioms Ghost.Reorganization.beforeRead
