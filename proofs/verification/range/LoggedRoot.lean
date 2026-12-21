import ForestLog

namespace Ghost.Range

-- A source item is a header hash and its credited work before leaf tagging.
def leaves (K : Hash) (xs : List Node) := xs.map (fun x => leaf K x.hash x.work)
def tags (xs : List Node) := xs.map (fun x => leafInput x.hash x.work)

def RangeLog (K : Hash) (xs : List Node) (root : Digest) (log : List Bytes) :=
  xs.length < 2^64 ∧ 0 < xs.length ∧ weight xs < capacity ∧
  ∃ roots u, ForestLog K (peaks xs.length) (leaves K xs) roots u ∧
    root = commit K xs.length roots ∧ log = bagFrames K xs.length roots ++ (u ++ tags xs)

variable {K : Hash} {xs ys : List Node} {u v : List Bytes} {root : Digest}

theorem leafLayout (K : Hash) (xs : List Node) :
    (leaves K xs).length = xs.length ∧ weight (leaves K xs) = weight xs := by
  simp [leaves,weight,List.map_map,Function.comp_def,leaf]

theorem logExistence (fits : xs.length < 2^64)
    (pass : fromLeaves K (leaves K xs) = some root) : ∃ u, RangeLog K xs root u := by
  obtain ⟨len,work⟩ := leafLayout K xs
  have full : 0 < xs.length := by
    cases xs with
    | nil => simp [leaves,emptyRange] at pass
    | cons => simp
  have lim : (leaves K xs).length < 2^64 := by omega
  have layout := (built K lim).1
  rw [len] at layout
  rw [checkedRoot K lim (by omega),len,work] at pass
  split at pass
  · obtain ⟨calls,seen⟩ := forestRecorded layout
    exact ⟨_,fits,full,by assumption,_,calls,seen,(Option.some.inj pass).symm,rfl⟩
  · contradiction

theorem logCorrect (log : RangeLog K xs root u) :
    fromLeaves K (leaves K xs) = some root := by
  obtain ⟨limit,full,room,r,l,trees,rfl,rfl⟩ := log
  obtain ⟨len,work⟩ := leafLayout K xs
  have raw := (recordedForest trees).1
  have ok : Forest K (peaks (leaves K xs).length) (leaves K xs) r := by rw [len]; exact raw
  rw [fullMatchesPeaks ok (by omega) (by omega),len,fromForest raw limit full,work,if_pos room]

theorem leafEquality (room : weight xs < capacity) (same : leaves K xs = leaves K ys)
    (bind : Binds K (tags xs) (tags ys)) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [leaves,List.map_cons] at same
      simp only [tags,List.map_cons] at bind
      obtain ⟨head,tail⟩ := List.cons.inj same
      obtain ⟨pair,others⟩ := headBind bind
      rw [weightCons] at room
      have eq := congrArg Node.work head
      change x.work = y.work at eq
      obtain ⟨id,w⟩ := recoverLeaf (by omega) (by omega) pair head
      rw [ih (by omega) tail others]
      have : x = y := by cases x; cases y; simp only at id w; rw [id,w]
      rw [this]

theorem sequenceBinding (first : RangeLog K xs root u) (second : RangeLog K ys root v)
    (bind : Binds K u v) : xs = ys := by
  obtain ⟨a,_,left,r,l,t,one,rfl⟩ := first
  obtain ⟨b,_,right,s,m,w,two,rfl⟩ := second
  obtain ⟨top,low⟩ := joint bind
  obtain ⟨nodes,inputs⟩ := joint low
  have rfacts := forestLayout (recordedForest t).1
  have sfacts := forestLayout (recordedForest w).1
  have room : weight r < capacity := by rw [rfacts.2.2,(leafLayout K xs).2]; exact left
  have cap : weight s < capacity := by rw [sfacts.2.2,(leafLayout K ys).2]; exact right
  obtain ⟨count,eq⟩ := openingCount a b room cap top (one.symm.trans two)
  have same := eq (by rw [rfacts.2.1,sfacts.2.1,count])
  rw [count] at t
  exact leafEquality left (boundForest t w room same nodes) inputs

end Ghost.Range

#print axioms Ghost.Range.leafLayout
#print axioms Ghost.Range.logExistence
#print axioms Ghost.Range.logCorrect
#print axioms Ghost.Range.leafEquality
#print axioms Ghost.Range.sequenceBinding
