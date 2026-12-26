import ReorgContinuity

namespace Ghost.Reorganization
open HeadPublication

-- A finite prefix of the cleanup loop's reads, including the uint64
-- wrap rule. The batch is pending while the loop obtains its inputs.
def probes (db : Store) (cold : Nat → Option Bytes) (p : Plan) (k : Nat) :=
  (List.range' (cutoff p + 1) k).map fun n => canonical db cold (n % (2^64))

structure Run (db : Store) (cold : Nat → Option Bytes) (p : Plan) (k : Nat) : Prop where
  dense : ∀ n, cutoff p < n → n ≤ cutoff p + k → canonical db cold n ≠ 0
  stop : canonical db cold (cutoff p + 1 + k) = 0
  bounded : cutoff p + 1 + k < 2^64

theorem probeLength (db : Store) (cold : Nat → Option Bytes) (p : Plan) (k : Nat) :
    (probes db cold p k).length = k := by simp [probes]

theorem startDense (db : Store) (cold : Nat → Option Bytes) (p : Plan) (k : Nat)
    (run : Run db cold p k) : 0 ∉ probes db cold p k := by
  intro hit
  obtain ⟨n,range,r⟩ := List.mem_map.mp hit
  obtain ⟨d,hd,rfl⟩ := List.mem_range'.mp range
  have h := run.bounded
  simp only [Nat.one_mul] at r
  rw [Nat.mod_eq_of_lt (by omega)] at r
  exact run.dense _ (by omega) (by omega) r

theorem probeStep (db : Store) (cold : Nat → Option Bytes) (p : Plan) (k : Nat) :
    probes db cold p (k+1) = probes db cold p k ++
      [canonical db cold ((cutoff p + 1 + k) % (2^64))] := by
  simp [probes, List.range'_1_concat]

theorem aboveCut (i : Block → Index) (db : Store) (cold : Nat → Option Bytes)
    (p : Plan) (tip : Block) (xs : List Nat) (span : Span p tip xs)
    (n : Nat) (above : cutoff p < n) :
    canonical (replay i db (intermediate p)) cold n = canonical db cold n := by
  have no : n ∉ heights (intermediate p) :=
    fun h => Nat.not_le_of_gt above ((markerBounds p tip xs span n).mp h).2
  simp only [canonical, outside i db (intermediate p) n no]

def marks (i : Block → Index) (db : Store) (cold : Nat → Option Bytes) (p : Plan) (k : Nat) :=
  probes (replay i db (intermediate p)) cold p (k + 1)

theorem readUntil (i : Block → Index) (db : Store) (cold : Nat → Option Bytes)
    (p : Plan) (tip : Block) (k : Nat) (run : Run db cold p k)
    (span : Span p tip (probes db cold p k)) :
    marks i db cold p k = probes db cold p k ++ [0] := by
  have h := run.bounded
  rw [marks, probeStep, Nat.mod_eq_of_lt h, aboveCut _ _ _ p tip _ span _ (by omega), run.stop]
  congr 1
  apply List.map_congr_left
  intro n hn
  obtain ⟨d,hd,rfl⟩ := List.mem_range'.mp hn
  simp only [Nat.one_mul]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact aboveCut _ _ _ _ _ _ span _ (by omega)

theorem deleteExactly (i : Block → Index) (db : Store) (cold : Nat → Option Bytes)
    (p : Plan) (tip : Block) (k : Nat) (run : Run db cold p k)
    (span : Span p tip (probes db cold p k)) :
    obsolete p (marks i db cold p k) = List.range' (cutoff p + 1) k := by
  rw [readUntil i db cold p tip k run span, obsolete,
      noWrap _ _ [] span.dense (Nat.le_of_lt span.bounded), probeLength]

theorem deriveSpan (parent : Nat → Nat) (a b : Block) (xs ys : List Block)
    (old : linked parent (a :: xs)) (new : linked parent (b :: ys))
    (p : Plan) (h : walk (a :: xs) (b :: ys) = .ok p) (changed : p.added ≠ [])
    (db : Store) (cold : Nat → Option Bytes) (k : Nat) (run : Run db cold p k) :
    Span p b (probes db cold p k) := by
  obtain ⟨_,_,cut⟩ := newNumbers parent a b xs ys old new p h
  have d := (distances parent a b xs ys old new p h).2.1
  have bound := run.bounded
  have pos : 0 < p.added.length := by cases x : p.added <;> simp_all
  apply fromWalk parent a b xs ys old new p h changed _ (startDense _ _ _ _ run)
  rw [probeLength]
  omega

def afterHead (i : Block → Index) (db : Store) (cold : Nat → Option Bytes)
    (p : Plan) (k : Nat) (tip : Block) :=
  publish i db p (marks i db cold p k) tip

theorem liveSuffix (parent : Nat → Nat) (a b : Block) (xs ys : List Block)
    (old : linked parent (a :: xs)) (new : linked parent (b :: ys))
    (p : Plan) (h : walk (a :: xs) (b :: ys) = .ok p)
    (i : Block → Index) (db : Store) (cold : Nat → Option Bytes) (k : Nat)
    (run : Run db cold p k) (u : Block) (member : u ∈ p.added)
    (bound : u.head.hash < 256^32) (live : cold u.head.number = some []) :
    canonical (afterHead i db cold p k b) cold u.head.number = u.head.hash := by
  have changed : p.added ≠ [] := List.ne_nil_of_mem member
  have span := deriveSpan _ _ _ _ _ old new p h changed db cold k run
  obtain ⟨_,v,c,_,right,_⟩ := common parent a b xs ys old new p h
  have split : u = b ∨ u ∈ intermediate p := by
    cases eq : p.added with
    | nil => contradiction
    | cons t tail =>
      rw [eq] at member right
      simp only [List.cons_append, List.cons.injEq] at right
      simpa [intermediate,eq,right.1] using member
  simp only [canonical, live, List.length_nil, if_true, afterHead]
  rcases split with rfl|prior
  · rw [currentMarker, decodeHash _ bound]
  · rw [readUntil i db cold p b k run span, beforeTip i db p b _ [] span u prior,
        decodeHash _ bound]

theorem liveVacated (i : Block → Index) (db : Store) (cold : Nat → Option Bytes)
    (p : Plan) (tip : Block) (k : Nat) (run : Run db cold p k)
    (span : Span p tip (probes db cold p k)) (n : Nat) (above : tip.head.number < n)
    (within : n ≤ cutoff p + k) (live : cold n = some []) :
    canonical (afterHead i db cold p k tip) cold n = 0 := by
  have seen : n ≤ cutoff p + (probes db cold p k).length := by rwa [probeLength]
  simp only [canonical, live, List.length_nil, if_true, afterHead]
  rw [readUntil i db cold p tip k run span, pastTip i db p tip _ [] span n above seen]
  rfl

theorem priorPrefix (i : Block → Index) (db : Store) (cold : Nat → Option Bytes)
    (p : Plan) (tip : Block) (k : Nat) (run : Run db cold p k)
    (span : Span p tip (probes db cold p k)) (n : Nat) (low : n ≤ p.anchor.head.number) :
    canonical (afterHead i db cold p k tip) cold n = canonical db cold n := by
  simp only [canonical, afterHead, readUntil i db cold p tip k run span,
    baseKept i db p tip _ [] span n low]

-- The cleanup batch changes the live database only. The archive takes
-- precedence on a hit. A failed callback returns the zero sentinel.
theorem archiveStable (i : Block → Index) (db : Store) (cold : Nat → Option Bytes)
    (p : Plan) (tip : Block) (k n : Nat) (other : cold n ≠ some []) :
    canonical (afterHead i db cold p k tip) cold n = canonical db cold n := by
  cases h : cold n with
  | none => rw [noCallback _ _ _ h, noCallback _ _ _ h]
  | some data =>
    have ne : data ≠ [] := by rintro rfl; contradiction
    rw [ancientFirst _ _ _ data ne h, ancientFirst _ _ _ data ne h]

theorem beyondGap (i : Block → Index) (db : Store) (cold : Nat → Option Bytes)
    (p : Plan) (tip : Block) (k : Nat) (run : Run db cold p k)
    (span : Span p tip (probes db cold p k)) (n : Nat)
    (later : cutoff p + 1 + k < n) :
    canonical (afterHead i db cold p k tip) cold n = canonical db cold n := by
  have f := span.final
  have no : n ∉ obsolete p (marks i db cold p k) := by
    rw [deleteExactly _ _ _ _ _ _ run span, List.mem_range']
    simp only [Nat.one_mul]
    rintro ⟨d,hd,rfl⟩
    omega
  have high : n ∉ heights (intermediate p) := by rw [markerBounds _ _ _ span]; omega
  simp only [canonical, afterHead, finalMarker, if_neg (by omega : n ≠ tip.head.number),
    if_neg no, outside i db _ n high]

end Ghost.Reorganization

#print axioms Ghost.Reorganization.probeLength
#print axioms Ghost.Reorganization.startDense
#print axioms Ghost.Reorganization.probeStep
#print axioms Ghost.Reorganization.aboveCut
#print axioms Ghost.Reorganization.readUntil
#print axioms Ghost.Reorganization.deleteExactly
#print axioms Ghost.Reorganization.deriveSpan
#print axioms Ghost.Reorganization.liveSuffix
#print axioms Ghost.Reorganization.liveVacated
#print axioms Ghost.Reorganization.priorPrefix
#print axioms Ghost.Reorganization.archiveStable
#print axioms Ghost.Reorganization.beyondGap
