import TreeKeep

namespace Ghost.CanonicalTrees

variable {s : Local} {q : Proof} {bs : List Block} {a h : Nat}

-- A successful branch checks each block against the result of exactly
-- its prefix. No retained or discarded prefix can escape comparison.
theorem eachBlock {base : Forest} {left right : List Block} {b : Block}
    (ok : (run q base (left ++ b::right)).error = none) :
    let pre := run q base left
    pre.error = none ∧ q.hashAt b.height = some b.hash ∧
      ∃ r, q.rootsAt b.height = some r ∧ b.digest = some r.digest ∧
        (applyBlock pre.state b).error = none ∧
        let actual := q.actual (applyBlock pre.state b).state
        actual.coin = r.coin ∧ actual.index = r.index ∧ actual.marker = r.marker := by
  induction left generalizing base with
  | nil =>
    cases e : (check q base b).error with
    | some cause => simp [run,e] at ok
    | none =>
      obtain ⟨hit,r,found,digest,written,roots⟩ := blockIff.mp e
      exact ⟨rfl,hit,r,found,digest,written,rootIff.mp roots⟩
  | cons old tail ih =>
    cases e : (check q base old).error with
    | some cause => simp [run,e] at ok
    | none =>
      simp only [List.cons_append,run,e] at ok ⊢
      exact ih ok

theorem checkedHeight {base : Forest} (ok : (run q base bs).error = none)
    (order : inOrder a q.tip bs = true) (after : a < h) (through : h ≤ q.tip) :
    bs[h-a-1]?.map Block.hash = q.hashAt h := by
  obtain ⟨len,ascending⟩ := orderedIff.mp order
  have valid : h-a-1 < bs.length := by omega
  let b := bs[h-a-1]
  have mem : b ∈ bs := List.getElem_mem valid
  obtain ⟨left,right,split⟩ := List.mem_iff_append.mp mem
  rw [split] at ok
  have matchHash := (eachBlock ok).2.1
  have number := congrArg (fun xs => xs[h-a-1]?) ascending
  dsimp only at number
  rw [List.getElem?_map,List.getElem?_eq_getElem valid,List.getElem?_range' (by omega)] at number
  have exactHeight : b.height = h := by
    change some b.height = some _ at number
    have found := Option.some.inj number
    omega
  rw [exactHeight] at matchHash
  rw [List.getElem?_eq_getElem valid,matchHash]
  rfl

theorem publishedHash (sound : Sound s) (go : select s q bs = .attach a)
    (ok : (trial s q bs a).error = none) (lo : tailStart s.checkpoint q.tip s.window ≤ h)
    (hi : h ≤ q.tip) :
    hashAt (follow s q bs).2 h = if h ≤ a then hashAt s h else q.hashAt h := by
  obtain ⟨_,found,_,_,order⟩ := attachIff.mp go
  obtain ⟨fromBase,_,toTip,_,_⟩ := (greatest found).1
  rw [tipHeight sound] at toTip
  rw [successReport go ok]
  let floor := tailStart s.checkpoint q.tip s.window
  let final := publish s q bs a (trial s q bs a)
  change hashAt final h = _
  have atFloor : final.checkpoint = floor := rfl
  have bounded : s.checkpoint ≤ floor := Nat.le_max_left _ _
  change floor ≤ h at lo
  rw [hashAt,atFloor]
  by_cases first : h = floor
  · subst h
    rw [if_pos rfl]
    have visible : (checkpointHash s bs a floor).isSome = true := checkpointAvailable sound go
    have projected : some final.hash = checkpointHash s bs a floor := by
      change some ((checkpointHash s bs a floor).getD 0) = _
      cases hit : checkpointHash s bs a floor <;> simp_all only [Option.isSome_none,Bool.false_eq_true]
      rfl
    rw [projected,checkpointHash]
    split
    · rfl
    apply checkedHeight ok order (by omega) hi
  rw [if_neg first,if_neg (by omega)]
  have rows : final.journal = (combined s q bs a).drop (floor-s.checkpoint) :=
    retainedIsDrop sound go ok floor
  have kept : (s.journal.take (a-s.checkpoint)).length = a-s.checkpoint := by
    rw [List.length_take]; omega
  rw [rows,List.getElem?_drop,combined,
    show floor-s.checkpoint+(h-(floor+1)) = h-(s.checkpoint+1) by omega]
  split
  next old =>
    rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt (by omega)]
    rw [hashAt,if_neg (by omega),if_neg (by omega)]
  next newer =>
    rw [List.getElem?_append_right (by omega),kept,
      show h-(s.checkpoint+1)-(a-s.checkpoint) = h-a-1 by omega]
    have projection : (trial s q bs a).entries.map Connected.block = bs := (runAccepted ok).2
    have atIndex := congrArg (fun xs => xs[h-a-1]?) projection
    dsimp only at atIndex
    rw [List.getElem?_map] at atIndex
    have want := checkedHeight ok order (by omega : a < h) hi
    rw [← atIndex,Option.map_map] at want
    exact want

theorem tipIndexed (sound : Sound s) : hashAt s (tip s) = some (tipHash s) := by
  rw [tipHeight sound,hashAt,tipHash,List.getLast?_eq_getElem?]
  by_cases empty : s.journal.length = 0
  · simp [List.length_eq_zero_iff.mp empty]
  have good : s.journal.length - 1 < s.journal.length := by omega
  rw [if_neg (by omega),if_neg (by omega),
    show s.checkpoint + s.journal.length - (s.checkpoint+1) = s.journal.length - 1 by omega,
    List.getElem?_eq_getElem good]
  rfl

theorem publishesTip (sound : Sound s) (go : select s q bs = .attach a)
    (ok : (trial s q bs a).error = none) (bound : q.hashAt q.tip = some q.tipHash) :
    tip (follow s q bs).2 = q.tip ∧ tipHash (follow s q bs).2 = q.tipHash := by
  obtain ⟨_,found,unequal,_,_⟩ := attachIff.mp go
  obtain ⟨base,_,_,limit,_⟩ := (greatest found).1
  have exactHeight : tip (follow s q bs).2 = q.tip := by
    rw [successReport go ok]
    exact (publishedWindow sound go ok).2.2.1
  refine ⟨exactHeight,Option.some.inj ?_⟩
  rw [← tipIndexed (maintained sound q bs),exactHeight,
    publishedHash sound go ok (by unfold tailStart; omega) (Nat.le_refl q.tip),if_neg (by omega),bound]

#print axioms eachBlock
#print axioms checkedHeight
#print axioms publishedHash
#print axioms tipIndexed
#print axioms publishesTip

end Ghost.CanonicalTrees
