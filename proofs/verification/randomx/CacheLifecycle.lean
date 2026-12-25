import KeySchedule

namespace Ghost.RandomX

/-- One resident RandomX cache entry (`consensus/randomx/cache.go`). -/
structure CacheEntry where
  key    : Nat
  refs   : Nat
  leases : Nat
  used   : Nat
  deriving DecidableEq, Repr

/-- Deterministic state machine model of `cacheSet` (`consensus/randomx/cache.go`). -/
structure CacheState where
  limit   : Nat
  entries : List CacheEntry
  recent  : List Nat
  tick    : Nat
  builds  : Nat
  frees   : Nat
  deriving DecidableEq, Repr

def CacheState.init (limit : Nat) : CacheState :=
  { limit := limit, entries := [], recent := [], tick := 0, builds := 0, frees := 0 }

def findEntry (entries : List CacheEntry) (k : Nat) : Option CacheEntry :=
  entries.find? (fun e => e.key == k)

def hasKey (entries : List CacheEntry) (k : Nat) : Bool :=
  entries.any (fun e => e.key == k)

def resident (s : CacheState) (k : Nat) : Prop :=
  ∃ e ∈ s.entries, e.key = k

def updateEntry (entries : List CacheEntry) (k : Nat) (f : CacheEntry → CacheEntry) : List CacheEntry :=
  entries.map (fun e => if e.key == k then f e else e)

def removeKey (entries : List CacheEntry) (k : Nat) : List CacheEntry :=
  entries.filter (fun e => e.key != k)

def dedupAux (seen : List Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if seen.contains x then dedupAux seen xs else x :: dedupAux (x :: seen) xs

def clampRecent (limit : Nat) (keys : List Nat) : List Nat :=
  (dedupAux [] keys).take (limit - 1)

/-- Exact model of `(*cacheSet).canGrow` (`consensus/randomx/cache.go`). -/
def canGrow (s : CacheState) (k : Nat) : Bool :=
  if s.entries.length ≥ s.limit then false
  else if s.recent.isEmpty || s.recent.contains k then true
  else !s.entries.any (fun e => !s.recent.contains e.key && e.leases == 0)

def pickOlder (acc : Option CacheEntry) (e : CacheEntry) : Option CacheEntry :=
  match acc with
  | none => some e
  | some best => if e.used < best.used then some e else some best

def oldestUnprotectedFree (recent : List Nat) (entries : List CacheEntry) : Option CacheEntry :=
  entries.foldl (fun acc e =>
    if !recent.contains e.key && e.refs == 0 then pickOlder acc e else acc) none

def hasLeasedUnprotected (recent : List Nat) (entries : List CacheEntry) : Bool :=
  entries.any (fun e => !recent.contains e.key && e.leases > 0)

def firstFreeRecent (entries : List CacheEntry) : List Nat → Option CacheEntry
  | [] => none
  | k :: ks =>
    match findEntry entries k with
    | some e => if e.refs == 0 then some e else firstFreeRecent entries ks
    | none => firstFreeRecent entries ks

/-- Exact model of `(*cacheSet).oldestFree` (`consensus/randomx/cache.go`). -/
def oldestFree (s : CacheState) : Option CacheEntry :=
  match oldestUnprotectedFree s.recent s.entries with
  | some v => some v
  | none =>
    if !hasLeasedUnprotected s.recent s.entries then none
    else firstFreeRecent s.entries s.recent.reverse

inductive CacheOp where
  | acquire (k : Nat)
  | acquireLease (k : Nat)
  | release (k : Nat)
  | releaseLease (k : Nat)
  | protect (keys : List Nat)
  deriving DecidableEq, Repr

/-- Single atomic transition of `cacheSet`. -/
def step (s : CacheState) (op : CacheOp) : CacheState :=
  match op with
  | .acquire k =>
    if hasKey s.entries k then
      let t := s.tick + 1
      { s with
        entries := updateEntry s.entries k (fun e => { e with refs := e.refs + 1, used := t })
        tick := t }
    else if canGrow s k then
      let t := s.tick + 1
      { s with
        entries := { key := k, refs := 1, leases := 0, used := t } :: s.entries
        tick := t
        builds := s.builds + 1 }
    else
      match oldestFree s with
      | none => s
      | some v =>
        let t := s.tick + 1
        { s with
          entries := { key := k, refs := 1, leases := 0, used := t } :: removeKey s.entries v.key
          tick := t
          builds := s.builds + 1
          frees := s.frees + 1 }
  | .acquireLease k =>
    if hasKey s.entries k then
      let t := s.tick + 1
      { s with
        entries := updateEntry s.entries k (fun e => { e with refs := e.refs + 1, leases := e.leases + 1, used := t })
        tick := t }
    else if canGrow s k then
      let t := s.tick + 1
      { s with
        entries := { key := k, refs := 1, leases := 1, used := t } :: s.entries
        tick := t
        builds := s.builds + 1 }
    else
      match oldestFree s with
      | none => s
      | some v =>
        let t := s.tick + 1
        { s with
          entries := { key := k, refs := 1, leases := 1, used := t } :: removeKey s.entries v.key
          tick := t
          builds := s.builds + 1
          frees := s.frees + 1 }
  | .release k =>
    { s with
      entries := updateEntry s.entries k (fun e =>
        if e.leases < e.refs then { e with refs := e.refs - 1 } else e) }
  | .releaseLease k =>
    { s with
      entries := updateEntry s.entries k (fun e =>
        if 0 < e.leases then { e with refs := e.refs - 1, leases := e.leases - 1 } else e) }
  | .protect keys =>
    { s with recent := clampRecent s.limit keys }

def run (s : CacheState) (ops : List CacheOp) : CacheState :=
  ops.foldl step s

/-- Core structural and memory-accounting invariants of `cacheSet`. -/
structure WellFormed (s : CacheState) : Prop where
  limitPos   : 0 < s.limit
  bounded    : s.entries.length ≤ s.limit
  uniqueKeys : (s.entries.map CacheEntry.key).Nodup
  leasesLe   : ∀ e ∈ s.entries, e.leases ≤ e.refs
  recentCap  : s.recent.length ≤ s.limit - 1
  recentDup  : s.recent.Nodup
  conserved  : s.builds = s.frees + s.entries.length

/-- No non-recent cache holds a long-lived sealer lease. -/
def NoStrayLeases (s : CacheState) : Prop :=
  ∀ e ∈ s.entries, e.key ∉ s.recent → e.leases = 0

/-- Count of resident entries outside the protected recent key set. -/
def nonRecentCount (s : CacheState) : Nat :=
  (s.entries.filter (fun e => !s.recent.contains e.key)).length

-- Helper lemmas on lists and entries

private theorem hasKey_iff (es : List CacheEntry) (k : Nat) :
    hasKey es k = true ↔ ∃ e ∈ es, e.key = k := by
  simp [hasKey]

private theorem hasKey_false_iff (es : List CacheEntry) (k : Nat) :
    hasKey es k = false ↔ ∀ e ∈ es, e.key ≠ k := by
  constructor
  · intro h e hmem heq
    have : hasKey es k = true := (hasKey_iff es k).mpr ⟨e, hmem, heq⟩
    simp [h] at this
  · intro h
    cases hk : hasKey es k
    · rfl
    · rcases (hasKey_iff es k).mp hk with ⟨e, hmem, heq⟩
      exact False.elim (h e hmem heq)

private theorem updateEntry_length (es : List CacheEntry) (k : Nat) (f : CacheEntry → CacheEntry) :
    (updateEntry es k f).length = es.length := by
  simp [updateEntry]

private theorem updateEntry_keys (es : List CacheEntry) (k : Nat) (f : CacheEntry → CacheEntry)
    (hkey : ∀ e, (f e).key = e.key) :
    (updateEntry es k f).map CacheEntry.key = es.map CacheEntry.key := by
  unfold updateEntry
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply]
  split
  · exact hkey e
  · rfl

private theorem mem_removeKey {es : List CacheEntry} {k : Nat} {e : CacheEntry} :
    e ∈ removeKey es k ↔ e ∈ es ∧ e.key ≠ k := by
  simp [removeKey]

private theorem removeKey_length_of_mem {es : List CacheEntry} {v : CacheEntry}
    (hnodup : (es.map CacheEntry.key).Nodup) (hmem : v ∈ es) :
    (removeKey es v.key).length + 1 = es.length := by
  induction es with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hxNotIn, hxsNodup⟩
    rcases List.mem_cons.mp hmem with rfl | hmemXs
    · have hfilt : removeKey (v :: xs) v.key = xs := by
        unfold removeKey
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [List.filter_eq_self]
        intro e he
        simp only [bne_iff_ne, ne_eq]
        intro heq
        exact hxNotIn (List.mem_map.mpr ⟨e, he, heq⟩)
      rw [hfilt]
      simp
    · have hxNe : x.key ≠ v.key := by
        intro heq
        exact hxNotIn (List.mem_map.mpr ⟨v, hmemXs, heq.symm⟩)
      have hfilt : removeKey (x :: xs) v.key = x :: removeKey xs v.key := by
        unfold removeKey
        simp [hxNe]
      rw [hfilt, List.length_cons, List.length_cons]
      have hih := ih hxsNodup hmemXs
      omega

private theorem removeKey_nodup {es : List CacheEntry} {k : Nat}
    (hnodup : (es.map CacheEntry.key).Nodup) :
    ((removeKey es k).map CacheEntry.key).Nodup := by
  induction es with
  | nil => simp [removeKey]
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hxNotIn, hxsNodup⟩
    unfold removeKey
    by_cases h : x.key = k
    · simp only [List.filter_cons, h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ih hxsNodup
    · simp only [List.filter_cons, bne_iff_ne, ne_eq, h, not_false_eq_true, ↓reduceIte,
        List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hxsNodup⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨e, he, heq⟩
      have heXs : e ∈ xs := (List.mem_filter.mp he).1
      exact hxNotIn (List.mem_map.mpr ⟨e, heXs, heq⟩)

private theorem dedupAux_spec (seen xs : List Nat) :
    (dedupAux seen xs).Nodup ∧ ∀ y ∈ dedupAux seen xs, y ∉ seen ∧ y ∈ xs := by
  induction xs generalizing seen with
  | nil => simp [dedupAux]
  | cons x xs ih =>
    unfold dedupAux
    cases hc : seen.contains x with
    | true =>
      simp only [↓reduceIte]
      have ⟨hnd, hmem⟩ := ih seen
      refine ⟨hnd, fun y hy => ?_⟩
      have ⟨hns, hmx⟩ := hmem y hy
      exact ⟨hns, List.mem_cons_of_mem x hmx⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      have hxNotSeen : x ∉ seen := by
        intro hm
        have := List.contains_iff_mem.mpr hm
        rw [this] at hc
        cases hc
      have ⟨hnd, hmem⟩ := ih (x :: seen)
      refine ⟨⟨?_, hnd⟩, fun y hy => ?_⟩
      · intro hxin
        have ⟨hns, _⟩ := hmem x hxin
        exact hns List.mem_cons_self
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨hxNotSeen, List.mem_cons_self⟩
        · have ⟨hns, hmx⟩ := hmem y hy'
          exact ⟨fun hs => hns (List.mem_cons_of_mem x hs), List.mem_cons_of_mem x hmx⟩

private theorem clampRecent_spec (limit : Nat) (keys : List Nat) :
    (clampRecent limit keys).length ≤ limit - 1 ∧ (clampRecent limit keys).Nodup := by
  unfold clampRecent
  have ⟨hnd, _⟩ := dedupAux_spec [] keys
  exact ⟨List.length_take_le _ _, hnd.sublist (List.take_sublist _ _)⟩

-- Properties of oldestUnprotectedFree, firstFreeRecent, and oldestFree

private theorem oldestUnprotectedFree_fold (recent : List Nat) (es : List CacheEntry)
    (acc : Option CacheEntry)
    (hacc : ∀ v, acc = some v → v.key ∉ recent ∧ v.refs = 0) :
    (∀ v, es.foldl (fun a e =>
        if !recent.contains e.key && e.refs == 0 then pickOlder a e else a) acc = some v →
      (acc = some v ∨ v ∈ es) ∧ v.key ∉ recent ∧ v.refs = 0 ∧
      (∀ u, acc = some u → v.used ≤ u.used) ∧
      (∀ e ∈ es, e.key ∉ recent → e.refs = 0 → v.used ≤ e.used)) ∧
    (∀ e ∈ es, e.key ∉ recent → e.refs = 0 →
      (es.foldl (fun a e =>
        if !recent.contains e.key && e.refs == 0 then pickOlder a e else a) acc).isSome = true) ∧
    (acc.isSome = true →
      (es.foldl (fun a e =>
        if !recent.contains e.key && e.refs == 0 then pickOlder a e else a) acc).isSome = true) := by
  induction es generalizing acc with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      simp only [List.foldl_nil] at hv
      refine ⟨Or.inl hv, (hacc v hv).1, (hacc v hv).2, ?_, fun _ hm => nomatch hm⟩
      intro u hu
      rw [hu] at hv
      cases hv
      exact Nat.le_refl _
    · intro _ hm
      exact nomatch hm
    · intro h
      simpa using h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases hcand : (!recent.contains x.key && (x.refs == 0)) with
    | true =>
      simp only [↓reduceIte]
      have hxNot : x.key ∉ recent := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcand
        intro hm
        have := List.contains_iff_mem.mpr hm
        rw [this] at hcand
        cases hcand.1
      have hxRef : x.refs = 0 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcand
        exact hcand.2
      have hacc' : ∀ v, pickOlder acc x = some v → v.key ∉ recent ∧ v.refs = 0 := by
        intro v hv
        cases acc with
        | none =>
          simp only [pickOlder, Option.some.injEq] at hv
          subst hv
          exact ⟨hxNot, hxRef⟩
        | some b =>
          simp only [pickOlder] at hv
          split at hv
          · simp only [Option.some.injEq] at hv
            subst hv
            exact ⟨hxNot, hxRef⟩
          · simp only [Option.some.injEq] at hv
            subst hv
            exact hacc b rfl
      have ⟨h1, _, h3⟩ := ih (pickOlder acc x) hacc'
      have hpickSome : (pickOlder acc x).isSome = true := by
        cases acc with
        | none => rfl
        | some b => simp only [pickOlder]; split <;> rfl
      refine ⟨fun v hv => ?_, fun _ _ _ _ => h3 hpickSome, fun _ => h3 hpickSome⟩
      have ⟨hsrc, hvr, hvref, hleAcc', hleXs⟩ := h1 v hv
      have hpickBound : ∀ u, acc = some u → v.used ≤ u.used := by
        intro u hu
        subst hu
        simp only [pickOlder] at hleAcc'
        by_cases hlt : x.used < u.used
        · simp only [hlt, ↓reduceIte] at hleAcc'
          have := hleAcc' x rfl
          omega
        · simp only [hlt, ↓reduceIte] at hleAcc'
          exact hleAcc' u rfl
      have hleX : v.used ≤ x.used := by
        cases haccEq : acc with
        | none =>
          simp only [haccEq, pickOlder] at hleAcc'
          exact hleAcc' x rfl
        | some b =>
          simp only [haccEq, pickOlder] at hleAcc'
          by_cases hlt : x.used < b.used
          · simp only [hlt, ↓reduceIte] at hleAcc'
            exact hleAcc' x rfl
          · simp only [hlt, ↓reduceIte] at hleAcc'
            have := hleAcc' b rfl
            omega
      have hmemRes : acc = some v ∨ v ∈ x :: xs := by
        rcases hsrc with hpick | hxs
        · cases haccEq : acc with
          | none =>
            simp only [haccEq, pickOlder, Option.some.injEq] at hpick
            subst hpick
            exact Or.inr List.mem_cons_self
          | some b =>
            simp only [haccEq, pickOlder] at hpick
            split at hpick
            · simp only [Option.some.injEq] at hpick
              subst hpick
              exact Or.inr List.mem_cons_self
            · simp only [Option.some.injEq] at hpick
              subst hpick
              exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem x hxs)
      refine ⟨hmemRes, hvr, hvref, hpickBound, fun e he hnr href => ?_⟩
      rcases List.mem_cons.mp he with rfl | heXs
      · exact hleX
      · exact hleXs e heXs hnr href
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ⟨h1, h2, h3⟩ := ih acc hacc
      refine ⟨fun v hv => ?_, fun e he hnr href => ?_, h3⟩
      · have ⟨hsrc, hvr, hvref, hleAcc, hleXs⟩ := h1 v hv
        refine ⟨hsrc.imp id (List.mem_cons_of_mem x), hvr, hvref, hleAcc, fun e he hnr href => ?_⟩
        rcases List.mem_cons.mp he with rfl | heXs
        · simp [href] at hcand
          exact False.elim (hnr hcand)
        · exact hleXs e heXs hnr href
      · rcases List.mem_cons.mp he with rfl | heXs
        · simp [href] at hcand
          exact False.elim (hnr hcand)
        · exact h2 e heXs hnr href

private theorem firstFreeRecent_spec (es : List CacheEntry) (ks : List Nat) {v : CacheEntry}
    (hv : firstFreeRecent es ks = some v) :
    v ∈ es ∧ v.refs = 0 ∧ v.key ∈ ks := by
  induction ks with
  | nil => simp [firstFreeRecent] at hv
  | cons k ks ih =>
    unfold firstFreeRecent at hv
    cases hf : findEntry es k with
    | none =>
      simp only [hf] at hv
      have ⟨hm, hr, hk⟩ := ih hv
      exact ⟨hm, hr, List.mem_cons_of_mem k hk⟩
    | some e =>
      simp only [hf] at hv
      by_cases href : e.refs = 0
      · simp only [href, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hv
        subst hv
        have hmem := List.mem_of_find?_eq_some hf
        have hkey : e.key = k := by
          have := List.find?_some hf
          simpa using this
        exact ⟨hmem, href, hkey ▸ List.mem_cons_self⟩
      · have hne : (e.refs == 0) = false := by simp [href]
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hv
        have ⟨hm, hr, hk⟩ := ih hv
        exact ⟨hm, hr, List.mem_cons_of_mem k hk⟩

-- Public theorems about oldestFree

theorem oldestFree_mem_and_free {s : CacheState} {v : CacheEntry}
    (hv : oldestFree s = some v) :
    v ∈ s.entries ∧ v.refs = 0 := by
  unfold oldestFree at hv
  cases hu : oldestUnprotectedFree s.recent s.entries with
  | some u =>
    simp only [hu, Option.some.injEq] at hv
    subst hv
    have ⟨h1, _, _⟩ := oldestUnprotectedFree_fold s.recent s.entries none (fun _ h => nomatch h)
    have ⟨hsrc, _, href, _, _⟩ := h1 u hu
    rcases hsrc with h | hmem
    · cases h
    · exact ⟨hmem, href⟩
  | none =>
    simp only [hu] at hv
    split at hv
    · cases hv
    · have ⟨hmem, href, _⟩ := firstFreeRecent_spec s.entries s.recent.reverse hv
      exact ⟨hmem, href⟩

theorem oldestFree_lru_unprotected {s : CacheState} {v : CacheEntry}
    (hv : oldestFree s = some v) (hunp : v.key ∉ s.recent) :
    ∀ e ∈ s.entries, e.key ∉ s.recent → e.refs = 0 → v.used ≤ e.used := by
  unfold oldestFree at hv
  cases hu : oldestUnprotectedFree s.recent s.entries with
  | some u =>
    simp only [hu, Option.some.injEq] at hv
    subst hv
    have ⟨h1, _, _⟩ := oldestUnprotectedFree_fold s.recent s.entries none (fun _ h => nomatch h)
    exact (h1 u hu).2.2.2.2
  | none =>
    simp only [hu] at hv
    split at hv
    · cases hv
    · have ⟨_, _, hmemRev⟩ := firstFreeRecent_spec s.entries s.recent.reverse hv
      exact False.elim (hunp (List.mem_reverse.mp hmemRev))

theorem oldestFree_unprotected_preferred {s : CacheState} {e : CacheEntry}
    (hmem : e ∈ s.entries) (hunp : e.key ∉ s.recent) (hfree : e.refs = 0) :
    ∃ v, oldestFree s = some v ∧ v.key ∉ s.recent ∧ v.refs = 0 := by
  have ⟨h1, h2, _⟩ := oldestUnprotectedFree_fold s.recent s.entries none (fun _ h => nomatch h)
  have hsome : (oldestUnprotectedFree s.recent s.entries).isSome = true := h2 e hmem hunp hfree
  cases hu : oldestUnprotectedFree s.recent s.entries with
  | none => simp [hu] at hsome
  | some v =>
    have ⟨_, hvnr, hvref, _, _⟩ := h1 v hu
    refine ⟨v, ?_, hvnr, hvref⟩
    simp [oldestFree, hu]

theorem oldestFree_preserves_recent {s : CacheState}
    (hno : NoStrayLeases s) {v : CacheEntry} (hv : oldestFree s = some v) :
    v.key ∉ s.recent := by
  have hleaseFalse : hasLeasedUnprotected s.recent s.entries = false := by
    cases hl : hasLeasedUnprotected s.recent s.entries
    · rfl
    · unfold hasLeasedUnprotected at hl
      rw [List.any_eq_true] at hl
      rcases hl with ⟨e, he, hcond⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
      have hnr : e.key ∉ s.recent := by
        intro hm
        have := List.contains_iff_mem.mpr hm
        rw [this] at hcond
        cases hcond.1
      have hz := hno e he hnr
      omega
  unfold oldestFree at hv
  cases hu : oldestUnprotectedFree s.recent s.entries with
  | some u =>
    simp only [hu, Option.some.injEq] at hv
    subst hv
    have ⟨h1, _, _⟩ := oldestUnprotectedFree_fold s.recent s.entries none (fun _ h => nomatch h)
    exact (h1 u hu).2.1
  | none =>
    simp [hu, hleaseFalse] at hv

theorem oldestFree_lends_older_before_current {s : CacheState} {hot older : Nat}
    {eOlder : CacheEntry} (hrec : s.recent = [hot, older])
    (hnoUnp : oldestUnprotectedFree s.recent s.entries = none)
    (hle : hasLeasedUnprotected s.recent s.entries = true)
    (hfind : findEntry s.entries older = some eOlder) (hfree : eOlder.refs = 0) :
    oldestFree s = some eOlder := by
  unfold oldestFree
  rw [hnoUnp, hle, hrec]
  simp [firstFreeRecent, hfind, hfree]

-- Well-formedness and bounded memory theorems

theorem init_wellFormed {limit : Nat} (hl : 0 < limit) :
    WellFormed (CacheState.init limit) := by
  refine ⟨hl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [CacheState.init]
  · simp [CacheState.init]
  · intro _ h; exact nomatch h
  · simp [CacheState.init]
  · simp [CacheState.init]
  · simp [CacheState.init]

theorem defaultInit_wellFormed :
    WellFormed (CacheState.init maxCaches) :=
  init_wellFormed (by decide)

theorem step_preserves_wellFormed (s : CacheState) (op : CacheOp) (hwf : WellFormed s) :
    WellFormed (step s op) := by
  cases op with
  | acquire k =>
    dsimp only [step]
    cases hhit : hasKey s.entries k with
    | true =>
      simp only [↓reduceIte]
      refine ⟨hwf.limitPos, ?_, ?_, ?_, hwf.recentCap, hwf.recentDup, ?_⟩
      · dsimp only; rw [updateEntry_length]; exact hwf.bounded
      · dsimp only
        rw [updateEntry_keys]
        · exact hwf.uniqueKeys
        · intro _; rfl
      · intro e he
        dsimp only at he
        rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
        have hle := hwf.leasesLe x hx
        by_cases hxk : x.key = k
        · simp only [hxk, beq_self_eq_true, ↓reduceIte]; omega
        · have hb : (x.key == k) = false := by simp [hxk]
          simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hle
      · dsimp only; rw [updateEntry_length]; exact hwf.conserved
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnotMem : k ∉ s.entries.map CacheEntry.key := by
        intro hm
        rcases List.mem_map.mp hm with ⟨e, he, heq⟩
        have ht := (hasKey_iff s.entries k).mpr ⟨e, he, heq⟩
        rw [ht] at hhit
        cases hhit
      cases hgrow : canGrow s k with
      | true =>
        simp only [↓reduceIte]
        have hlt : s.entries.length < s.limit := by
          unfold canGrow at hgrow
          split at hgrow
          · cases hgrow
          · omega
        refine ⟨hwf.limitPos, ?_, ?_, ?_, hwf.recentCap, hwf.recentDup, ?_⟩
        · dsimp only [List.length_cons]; omega
        · simp only [List.map_cons, List.nodup_cons]
          exact ⟨hnotMem, hwf.uniqueKeys⟩
        · intro e he
          dsimp only at he
          rcases List.mem_cons.mp he with rfl | he'
          · exact Nat.le_refl 0 |> fun _ => by simp
          · exact hwf.leasesLe e he'
        · dsimp only [List.length_cons]
          have hc := hwf.conserved
          omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hv : oldestFree s with
        | none => exact hwf
        | some v =>
          have ⟨hvMem, _⟩ := oldestFree_mem_and_free hv
          have hremLen := removeKey_length_of_mem hwf.uniqueKeys hvMem
          have hbd := hwf.bounded
          have hcons := hwf.conserved
          refine ⟨hwf.limitPos, ?_, ?_, ?_, hwf.recentCap, hwf.recentDup, ?_⟩
          · dsimp only [List.length_cons]; omega
          · simp only [List.map_cons, List.nodup_cons]
            refine ⟨?_, removeKey_nodup hwf.uniqueKeys⟩
            intro hm
            rcases List.mem_map.mp hm with ⟨e, he, heq⟩
            exact hnotMem (List.mem_map.mpr ⟨e, (mem_removeKey.mp he).1, heq⟩)
          · intro e he
            dsimp only at he
            rcases List.mem_cons.mp he with rfl | he'
            · simp
            · exact hwf.leasesLe e (mem_removeKey.mp he').1
          · dsimp only [List.length_cons]; omega
  | acquireLease k =>
    dsimp only [step]
    cases hhit : hasKey s.entries k with
    | true =>
      simp only [↓reduceIte]
      refine ⟨hwf.limitPos, ?_, ?_, ?_, hwf.recentCap, hwf.recentDup, ?_⟩
      · dsimp only; rw [updateEntry_length]; exact hwf.bounded
      · dsimp only
        rw [updateEntry_keys]
        · exact hwf.uniqueKeys
        · intro _; rfl
      · intro e he
        dsimp only at he
        rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
        have hle := hwf.leasesLe x hx
        by_cases hxk : x.key = k
        · simp only [hxk, beq_self_eq_true, ↓reduceIte]; omega
        · have hb : (x.key == k) = false := by simp [hxk]
          simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hle
      · dsimp only; rw [updateEntry_length]; exact hwf.conserved
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnotMem : k ∉ s.entries.map CacheEntry.key := by
        intro hm
        rcases List.mem_map.mp hm with ⟨e, he, heq⟩
        have ht := (hasKey_iff s.entries k).mpr ⟨e, he, heq⟩
        rw [ht] at hhit
        cases hhit
      cases hgrow : canGrow s k with
      | true =>
        simp only [↓reduceIte]
        have hlt : s.entries.length < s.limit := by
          unfold canGrow at hgrow
          split at hgrow
          · cases hgrow
          · omega
        refine ⟨hwf.limitPos, ?_, ?_, ?_, hwf.recentCap, hwf.recentDup, ?_⟩
        · dsimp only [List.length_cons]; omega
        · simp only [List.map_cons, List.nodup_cons]
          exact ⟨hnotMem, hwf.uniqueKeys⟩
        · intro e he
          dsimp only at he
          rcases List.mem_cons.mp he with rfl | he'
          · simp
          · exact hwf.leasesLe e he'
        · dsimp only [List.length_cons]
          have hc := hwf.conserved
          omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hv : oldestFree s with
        | none => exact hwf
        | some v =>
          have ⟨hvMem, _⟩ := oldestFree_mem_and_free hv
          have hremLen := removeKey_length_of_mem hwf.uniqueKeys hvMem
          have hbd := hwf.bounded
          have hcons := hwf.conserved
          refine ⟨hwf.limitPos, ?_, ?_, ?_, hwf.recentCap, hwf.recentDup, ?_⟩
          · dsimp only [List.length_cons]; omega
          · simp only [List.map_cons, List.nodup_cons]
            refine ⟨?_, removeKey_nodup hwf.uniqueKeys⟩
            intro hm
            rcases List.mem_map.mp hm with ⟨e, he, heq⟩
            exact hnotMem (List.mem_map.mpr ⟨e, (mem_removeKey.mp he).1, heq⟩)
          · intro e he
            dsimp only at he
            rcases List.mem_cons.mp he with rfl | he'
            · simp
            · exact hwf.leasesLe e (mem_removeKey.mp he').1
          · dsimp only [List.length_cons]; omega
  | release k =>
    dsimp only [step]
    refine ⟨hwf.limitPos, ?_, ?_, ?_, hwf.recentCap, hwf.recentDup, ?_⟩
    · dsimp only; rw [updateEntry_length]; exact hwf.bounded
    · dsimp only
      rw [updateEntry_keys (hkey := fun e => by split <;> rfl)]
      exact hwf.uniqueKeys
    · intro e he
      dsimp only at he
      rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
      have hle := hwf.leasesLe x hx
      by_cases hxk : x.key = k
      · simp only [hxk, beq_self_eq_true, ↓reduceIte]
        by_cases hlt : x.leases < x.refs
        · simp only [hlt, ↓reduceIte]; omega
        · simp only [hlt, ↓reduceIte]; exact hle
      · have hb : (x.key == k) = false := by simp [hxk]
        simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hle
    · dsimp only; rw [updateEntry_length]; exact hwf.conserved
  | releaseLease k =>
    dsimp only [step]
    refine ⟨hwf.limitPos, ?_, ?_, ?_, hwf.recentCap, hwf.recentDup, ?_⟩
    · dsimp only; rw [updateEntry_length]; exact hwf.bounded
    · dsimp only
      rw [updateEntry_keys (hkey := fun e => by split <;> rfl)]
      exact hwf.uniqueKeys
    · intro e he
      dsimp only at he
      rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
      have hle := hwf.leasesLe x hx
      by_cases hxk : x.key = k
      · simp only [hxk, beq_self_eq_true, ↓reduceIte]
        by_cases hpos : 0 < x.leases
        · simp only [hpos, ↓reduceIte]; omega
        · simp only [hpos, ↓reduceIte]; exact hle
      · have hb : (x.key == k) = false := by simp [hxk]
        simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hle
    · dsimp only; rw [updateEntry_length]; exact hwf.conserved
  | protect keys =>
    dsimp only [step]
    have ⟨hcap, hnd⟩ := clampRecent_spec s.limit keys
    exact ⟨hwf.limitPos, hwf.bounded, hwf.uniqueKeys, hwf.leasesLe, hcap, hnd, hwf.conserved⟩

theorem run_preserves_wellFormed (s : CacheState) (ops : List CacheOp) (hwf : WellFormed s) :
    WellFormed (run s ops) := by
  induction ops generalizing s with
  | nil => exact hwf
  | cons op rest ih =>
    exact ih (step s op) (step_preserves_wellFormed s op hwf)

private theorem step_preserves_limit (s : CacheState) (op : CacheOp) :
    (step s op).limit = s.limit := by
  cases op with
  | acquire k =>
    dsimp only [step]
    cases hasKey s.entries k
    · cases canGrow s k
      · cases oldestFree s <;> rfl
      · rfl
    · rfl
  | acquireLease k =>
    dsimp only [step]
    cases hasKey s.entries k
    · cases canGrow s k
      · cases oldestFree s <;> rfl
      · rfl
    · rfl
  | release _ => rfl
  | releaseLease _ => rfl
  | protect _ => rfl

theorem run_bounded_entries (s : CacheState) (ops : List CacheOp) (hwf : WellFormed s) :
    (run s ops).entries.length ≤ s.limit ∧
    (run s ops).builds = (run s ops).frees + (run s ops).entries.length := by
  have hlim : ∀ t (xs : List CacheOp), (run t xs).limit = t.limit := by
    intro t xs
    induction xs generalizing t with
    | nil => rfl
    | cons op rest ih =>
      exact (ih (step t op)).trans (step_preserves_limit t op)
  have hwf' := run_preserves_wellFormed s ops hwf
  rw [← hlim s ops]
  exact ⟨hwf'.bounded, hwf'.conserved⟩

theorem default_bounded_maxCaches (ops : List CacheOp) :
    (run (CacheState.init maxCaches) ops).entries.length ≤ maxCaches :=
  (run_bounded_entries (CacheState.init maxCaches) ops defaultInit_wellFormed).1

-- Deterministic hit and held-entry safety

theorem acquire_hit_deterministic {s : CacheState} {k : Nat} (hres : resident s k) :
    (step s (.acquire k)).entries.length = s.entries.length ∧
    (step s (.acquire k)).builds = s.builds ∧
    (step s (.acquire k)).frees = s.frees ∧
    (∀ k', resident (step s (.acquire k)) k' ↔ resident s k') ∧
    ∃ e ∈ (step s (.acquire k)).entries, e.key = k ∧ e.used = s.tick + 1 := by
  have hhk : hasKey s.entries k = true := (hasKey_iff s.entries k).mpr hres
  have hstep : step s (.acquire k) =
      { s with
        entries := updateEntry s.entries k (fun e => { e with refs := e.refs + 1, used := s.tick + 1 })
        tick := s.tick + 1 } := by
    simp [step, hhk]
  rw [hstep]
  refine ⟨updateEntry_length _ _ _, rfl, rfl, fun k' => ?_, ?_⟩
  · constructor
    · rintro ⟨e, he, rfl⟩
      rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
      by_cases h : x.key = k
      · exact ⟨x, hx, by simp [h]⟩
      · exact ⟨x, hx, by simp [h]⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨if x.key == k then { x with refs := x.refs + 1, used := s.tick + 1 } else x,
        List.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
      split <;> rfl
  · rcases hres with ⟨x, hx, hxk⟩
    refine ⟨{ x with refs := x.refs + 1, used := s.tick + 1 }, ?_, hxk, rfl⟩
    have hm : (if x.key == k then { x with refs := x.refs + 1, used := s.tick + 1 } else x) ∈
        updateEntry s.entries k (fun e => { e with refs := e.refs + 1, used := s.tick + 1 }) :=
      List.mem_map.mpr ⟨x, hx, rfl⟩
    simpa [hxk] using hm

private theorem eq_of_mem_nodup_key {es : List CacheEntry} {e₁ e₂ : CacheEntry}
    (hnd : (es.map CacheEntry.key).Nodup) (h1 : e₁ ∈ es) (h2 : e₂ ∈ es) (hk : e₁.key = e₂.key) :
    e₁ = e₂ := by
  induction es with
  | nil => cases h1
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hxNot, hxsNd⟩
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact False.elim (hxNot (List.mem_map.mpr ⟨e₂, h2', hk.symm⟩))
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact False.elim (hxNot (List.mem_map.mpr ⟨e₁, h1', hk⟩))
      · exact ih hxsNd h1' h2'

theorem held_never_evicted {s : CacheState} {e : CacheEntry} (hwf : WellFormed s)
    (hmem : e ∈ s.entries) (hheld : 0 < e.refs) (k : Nat) :
    resident (step s (.acquire k)) e.key := by
  dsimp only [step]
  cases hhit : hasKey s.entries k with
  | true =>
    simp only [↓reduceIte]
    refine ⟨if e.key == k then { e with refs := e.refs + 1, used := s.tick + 1 } else e,
      List.mem_map.mpr ⟨e, hmem, rfl⟩, ?_⟩
    split <;> rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hgrow : canGrow s k with
    | true =>
      simp only [↓reduceIte]
      exact ⟨e, List.mem_cons_of_mem _ hmem, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hv : oldestFree s with
      | none => exact ⟨e, hmem, rfl⟩
      | some v =>
        have ⟨hvMem, hvref⟩ := oldestFree_mem_and_free hv
        have hne : e.key ≠ v.key := by
          intro heq
          have hEv := eq_of_mem_nodup_key hwf.uniqueKeys hmem hvMem heq
          subst hEv
          omega
        exact ⟨e, List.mem_cons_of_mem _ (mem_removeKey.mpr ⟨hmem, hne⟩), rfl⟩

-- Epoch-boundary anti-thrashing theorems

/-- Verification traffic (acquires and releases without changing protection or acquiring non-recent leases). -/
def VerificationOp (recent : List Nat) : CacheOp → Prop
  | .acquire _ => True
  | .release _ => True
  | .releaseLease _ => True
  | .acquireLease k => k ∈ recent
  | .protect _ => False

private theorem step_preserves_recent_of_verif {s : CacheState} {op : CacheOp}
    (hop : VerificationOp s.recent op) :
    (step s op).recent = s.recent := by
  cases op with
  | acquire k =>
    dsimp only [step]
    cases hasKey s.entries k
    · cases canGrow s k
      · cases oldestFree s <;> rfl
      · rfl
    · rfl
  | acquireLease k =>
    dsimp only [step]
    cases hasKey s.entries k
    · cases canGrow s k
      · cases oldestFree s <;> rfl
      · rfl
    · rfl
  | release _ => rfl
  | releaseLease _ => rfl
  | protect _ => exact nomatch hop

private theorem step_preserves_noStrayLeases {s : CacheState} {op : CacheOp}
    (hno : NoStrayLeases s) (hop : VerificationOp s.recent op) :
    NoStrayLeases (step s op) := by
  have hrec := step_preserves_recent_of_verif hop
  intro e he hnr
  rw [hrec] at hnr
  cases op with
  | acquire k =>
    dsimp only [step] at he
    cases hhit : hasKey s.entries k with
    | true =>
      simp only [hhit, ↓reduceIte] at he
      rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
      by_cases hk : x.key = k
      · simp only [hk, beq_self_eq_true, ↓reduceIte] at hnr ⊢
        exact hno x hx (by simpa [hk] using hnr)
      · have hb : (x.key == k) = false := by simp [hk]
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hnr ⊢
        exact hno x hx hnr
    | false =>
      simp only [hhit, Bool.false_eq_true, ↓reduceIte] at he
      cases hgrow : canGrow s k with
      | true =>
        simp only [hgrow, ↓reduceIte] at he
        rcases List.mem_cons.mp he with rfl | he'
        · rfl
        · exact hno e he' hnr
      | false =>
        simp only [hgrow, Bool.false_eq_true, ↓reduceIte] at he
        cases hv : oldestFree s with
        | none =>
          simp only [hv] at he
          exact hno e he hnr
        | some v =>
          simp only [hv] at he
          rcases List.mem_cons.mp he with rfl | he'
          · rfl
          · exact hno e (mem_removeKey.mp he').1 hnr
  | acquireLease k =>
    have hkRec : k ∈ s.recent := hop
    dsimp only [step] at he
    cases hhit : hasKey s.entries k with
    | true =>
      simp only [hhit, ↓reduceIte] at he
      rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
      by_cases hk : x.key = k
      · simp only [hk, beq_self_eq_true, ↓reduceIte] at hnr
        exact False.elim (hnr (hk ▸ hkRec))
      · have hb : (x.key == k) = false := by simp [hk]
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hnr ⊢
        exact hno x hx hnr
    | false =>
      simp only [hhit, Bool.false_eq_true, ↓reduceIte] at he
      cases hgrow : canGrow s k with
      | true =>
        simp only [hgrow, ↓reduceIte] at he
        rcases List.mem_cons.mp he with rfl | he'
        · exact False.elim (hnr hkRec)
        · exact hno e he' hnr
      | false =>
        simp only [hgrow, Bool.false_eq_true, ↓reduceIte] at he
        cases hv : oldestFree s with
        | none =>
          simp only [hv] at he
          exact hno e he hnr
        | some v =>
          simp only [hv] at he
          rcases List.mem_cons.mp he with rfl | he'
          · exact False.elim (hnr hkRec)
          · exact hno e (mem_removeKey.mp he').1 hnr
  | release k =>
    dsimp only [step] at he
    rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
    by_cases hk : x.key = k
    · simp only [hk, beq_self_eq_true, ↓reduceIte] at hnr ⊢
      by_cases hlt : x.leases < x.refs
      · simp only [hlt, ↓reduceIte] at hnr ⊢
        exact hno x hx (by simpa [hk] using hnr)
      · simp only [hlt, ↓reduceIte] at hnr ⊢
        exact hno x hx hnr
    · have hb : (x.key == k) = false := by simp [hk]
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hnr ⊢
      exact hno x hx hnr
  | releaseLease k =>
    dsimp only [step] at he
    rcases List.mem_map.mp he with ⟨x, hx, rfl⟩
    by_cases hk : x.key = k
    · simp only [hk, beq_self_eq_true, ↓reduceIte] at hnr ⊢
      by_cases hpos : 0 < x.leases
      · simp only [hpos, ↓reduceIte] at hnr ⊢
        have hz := hno x hx (by simpa [hk] using hnr)
        omega
      · simp only [hpos, ↓reduceIte] at hnr ⊢
        exact hno x hx hnr
    · have hb : (x.key == k) = false := by simp [hk]
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hnr ⊢
      exact hno x hx hnr
  | protect _ => exact nomatch hop

private theorem step_preserves_recent_resident {s : CacheState} {op : CacheOp} {k : Nat}
    (hno : NoStrayLeases s) (hop : VerificationOp s.recent op)
    (hkRec : k ∈ s.recent) (hres : resident s k) :
    resident (step s op) k := by
  rcases hres with ⟨e, he, hek⟩
  cases op with
  | acquire q =>
    dsimp only [step]
    cases hhit : hasKey s.entries q with
    | true =>
      simp only [↓reduceIte]
      refine ⟨if e.key == q then { e with refs := e.refs + 1, used := s.tick + 1 } else e,
        List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
      split <;> exact hek
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hgrow : canGrow s q with
      | true =>
        simp only [↓reduceIte]
        exact ⟨e, List.mem_cons_of_mem _ he, hek⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hv : oldestFree s with
        | none => exact ⟨e, he, hek⟩
        | some v =>
          have hvnr := oldestFree_preserves_recent hno hv
          have hne : e.key ≠ v.key := by
            intro heq
            exact hvnr (heq ▸ hek ▸ hkRec)
          exact ⟨e, List.mem_cons_of_mem _ (mem_removeKey.mpr ⟨he, hne⟩), hek⟩
  | acquireLease q =>
    dsimp only [step]
    cases hhit : hasKey s.entries q with
    | true =>
      simp only [↓reduceIte]
      refine ⟨if e.key == q then { e with refs := e.refs + 1, leases := e.leases + 1, used := s.tick + 1 } else e,
        List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
      split <;> exact hek
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hgrow : canGrow s q with
      | true =>
        simp only [↓reduceIte]
        exact ⟨e, List.mem_cons_of_mem _ he, hek⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hv : oldestFree s with
        | none => exact ⟨e, he, hek⟩
        | some v =>
          have hvnr := oldestFree_preserves_recent hno hv
          have hne : e.key ≠ v.key := by
            intro heq
            exact hvnr (heq ▸ hek ▸ hkRec)
          exact ⟨e, List.mem_cons_of_mem _ (mem_removeKey.mpr ⟨he, hne⟩), hek⟩
  | release q =>
    dsimp only [step]
    refine ⟨if e.key == q then (if e.leases < e.refs then { e with refs := e.refs - 1 } else e) else e,
      List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
    split
    · split <;> exact hek
    · exact hek
  | releaseLease q =>
    dsimp only [step]
    refine ⟨if e.key == q then (if 0 < e.leases then { e with refs := e.refs - 1, leases := e.leases - 1 } else e) else e,
      List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
    split
    · split <;> exact hek
    · exact hek
  | protect _ => exact nomatch hop

theorem epoch_keys_no_thrash {s : CacheState} {ops : List CacheOp} {k : Nat}
    (hno : NoStrayLeases s) (hkRec : k ∈ s.recent) (hres : resident s k)
    (hops : ∀ op ∈ ops, VerificationOp s.recent op) :
    resident (run s ops) k := by
  induction ops generalizing s with
  | nil => exact hres
  | cons op rest ih =>
    have hop := hops op List.mem_cons_self
    have hrec := step_preserves_recent_of_verif hop
    have hno' := step_preserves_noStrayLeases hno hop
    have hres' := step_preserves_recent_resident hno hop hkRec hres
    exact ih hno' (hrec ▸ hkRec) hres' (fun o ho => hrec ▸ hops o (List.mem_cons_of_mem op ho))

theorem epoch_boundary_no_thrash {e l tip : Nat} (he : 0 < e)
    {s : CacheState} {ops : List CacheOp}
    (hrec : s.recent = recentHeights e l tip)
    (hno : NoStrayLeases s)
    (hresTip : resident s (seedHeight e l tip))
    (hresNext : resident s (seedHeight e l (tip + 1)))
    (hops : ∀ op ∈ ops, VerificationOp s.recent op) :
    resident (run s ops) (seedHeight e l tip) ∧
    resident (run s ops) (seedHeight e l (tip + 1)) := by
  have ⟨hTipIn, hNextIn, _, _⟩ := recentHeights_covers_tip_and_next (l := l) he tip
  exact ⟨epoch_keys_no_thrash hno (hrec ▸ hTipIn) hresTip hops,
         epoch_keys_no_thrash hno (hrec ▸ hNextIn) hresNext hops⟩

-- Non-recent slot cap and immediate admissibility of protected epoch keys

private theorem filter_updateEntry_length (es : List CacheEntry) (k : Nat)
    (f : CacheEntry → CacheEntry) (p : Nat → Bool) (hkey : ∀ e, (f e).key = e.key) :
    ((updateEntry es k f).filter (fun e => p e.key)).length =
      (es.filter (fun e => p e.key)).length := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    unfold updateEntry at ih ⊢
    simp only [List.map_cons, List.filter_cons]
    by_cases h : x.key = k
    · simp only [h, beq_self_eq_true, ↓reduceIte, hkey]
      cases p k <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, ih]
    · have hb : (x.key == k) = false := by simp [h]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      cases p x.key <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, ih]

private theorem filter_removeKey_nonRecent {es : List CacheEntry} {v : CacheEntry}
    {recent : List Nat} (hnodup : (es.map CacheEntry.key).Nodup)
    (hmem : v ∈ es) (hvnr : v.key ∉ recent) :
    ((removeKey es v.key).filter (fun e => !recent.contains e.key)).length + 1 =
      (es.filter (fun e => !recent.contains e.key)).length := by
  induction es with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hxNotIn, hxsNodup⟩
    rcases List.mem_cons.mp hmem with rfl | hmemXs
    · have hfilt : removeKey (v :: xs) v.key = xs := by
        unfold removeKey
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [List.filter_eq_self]
        intro e he
        simp only [bne_iff_ne, ne_eq]
        intro heq
        exact hxNotIn (List.mem_map.mpr ⟨e, he, heq⟩)
      have hnc : (!recent.contains v.key) = true := by
        cases hc : recent.contains v.key
        · rfl
        · exact False.elim (hvnr (List.contains_iff_mem.mp hc))
      rw [hfilt, List.filter_cons, hnc]
      simp only [↓reduceIte, List.length_cons]
    · have hxNe : x.key ≠ v.key := by
        intro heq
        exact hxNotIn (List.mem_map.mpr ⟨v, hmemXs, heq.symm⟩)
      have hfilt : removeKey (x :: xs) v.key = x :: removeKey xs v.key := by
        unfold removeKey
        simp [hxNe]
      rw [hfilt, List.filter_cons, List.filter_cons]
      have hih := ih hxsNodup hmemXs
      cases (!recent.contains x.key)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hih
      · simp only [↓reduceIte, List.length_cons]; omega

theorem nonRecentCount_le_one_preserved {s : CacheState} {op : CacheOp}
    (hwf : WellFormed s) (hno : NoStrayLeases s) (hrecNe : s.recent ≠ [])
    (hcap : nonRecentCount s ≤ 1) (hop : VerificationOp s.recent op) :
    nonRecentCount (step s op) ≤ 1 := by
  cases op with
  | acquire k =>
    dsimp only [step]
    cases hhit : hasKey s.entries k with
    | true =>
      simp only [↓reduceIte, nonRecentCount]
      rw [filter_updateEntry_length (p := fun x => !s.recent.contains x)]
      · exact hcap
      · intro _; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hgrow : canGrow s k with
      | true =>
        simp only [↓reduceIte, nonRecentCount, List.filter_cons]
        cases hkr : s.recent.contains k with
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact hcap
        | false =>
          simp only [Bool.not_false, ↓reduceIte, List.length_cons]
          have hzero : nonRecentCount s = 0 := by
            unfold nonRecentCount
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro e he hnrB
            have hnr : e.key ∉ s.recent := by
              intro hm
              have hct := List.contains_iff_mem.mpr hm
              simp only [hct, Bool.not_true, Bool.false_eq_true] at hnrB
            have hle0 := hno e he hnr
            unfold canGrow at hgrow
            have hisEmpty : s.recent.isEmpty = false := by
              cases hrec : s.recent with
              | nil => exact False.elim (hrecNe hrec)
              | cons _ _ => rfl
            split at hgrow
            · cases hgrow
            · simp only [hisEmpty, hkr, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                Bool.not_eq_true', List.any_eq_false] at hgrow
              have hne := hgrow e he
              simp [hle0] at hne
              exact hnr hne
          unfold nonRecentCount at hzero
          omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hv : oldestFree s with
        | none => exact hcap
        | some v =>
          have ⟨hvMem, _⟩ := oldestFree_mem_and_free hv
          have hvnr := oldestFree_preserves_recent hno hv
          have hrem := filter_removeKey_nonRecent hwf.uniqueKeys hvMem hvnr
          simp only [nonRecentCount, List.filter_cons]
          unfold nonRecentCount at hcap
          cases (!s.recent.contains k)
          · simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [↓reduceIte, List.length_cons]; omega
  | acquireLease k =>
    have hkRec : k ∈ s.recent := hop
    have hkCont : s.recent.contains k = true := List.contains_iff_mem.mpr hkRec
    dsimp only [step]
    cases hhit : hasKey s.entries k with
    | true =>
      simp only [↓reduceIte, nonRecentCount]
      rw [filter_updateEntry_length (p := fun x => !s.recent.contains x)]
      · exact hcap
      · intro _; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hgrow : canGrow s k with
      | true =>
        simp only [↓reduceIte, nonRecentCount, List.filter_cons, hkCont, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        exact hcap
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hv : oldestFree s with
        | none => exact hcap
        | some v =>
          have ⟨hvMem, _⟩ := oldestFree_mem_and_free hv
          have hvnr := oldestFree_preserves_recent hno hv
          have hrem := filter_removeKey_nonRecent hwf.uniqueKeys hvMem hvnr
          simp only [nonRecentCount, List.filter_cons, hkCont, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte]
          unfold nonRecentCount at hcap
          omega
  | release k =>
    dsimp only [step]
    unfold nonRecentCount
    rw [filter_updateEntry_length (p := fun x => !s.recent.contains x) (hkey := fun e => by split <;> rfl)]
    exact hcap
  | releaseLease k =>
    dsimp only [step]
    unfold nonRecentCount
    rw [filter_updateEntry_length (p := fun x => !s.recent.contains x) (hkey := fun e => by split <;> rfl)]
    exact hcap
  | protect _ => exact nomatch hop

private theorem count_partition (es : List CacheEntry) (recent : List Nat) :
    es.length = (es.filter (fun e => recent.contains e.key)).length +
                (es.filter (fun e => !recent.contains e.key)).length := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.filter_cons]
    cases recent.contains x.key
    · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, List.length_cons]; omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega

private theorem nodup_length_le_of_subset {l₁ l₂ : List Nat}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a as ih =>
    simp only [List.nodup_cons] at hnd
    rcases hnd with ⟨haNot, hasNd⟩
    have haIn : a ∈ l₂ := hsub a List.mem_cons_self
    have hrem : (l₂.filter (fun y => y != a)).length < l₂.length := by
      clear ih haNot hasNd hsub as
      induction l₂ with
      | nil => cases haIn
      | cons b bs ihb =>
        rcases List.mem_cons.mp haIn with rfl | haBs
        · simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          have := List.length_filter_le (fun y => y != a) bs
          omega
        · have hlt := ihb haBs
          simp only [List.filter_cons, List.length_cons]
          cases (b != a)
          · simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [↓reduceIte, List.length_cons]; omega
    have hsub' : ∀ x ∈ as, x ∈ l₂.filter (fun y => y != a) := by
      intro x hx
      have hne : x ≠ a := fun heq => haNot (heq ▸ hx)
      exact List.mem_filter.mpr ⟨hsub x (List.mem_cons_of_mem a hx), by simp [hne]⟩
    have hle := ih hasNd hsub'
    simp only [List.length_cons]
    omega

private theorem filter_in_recent_le {es : List CacheEntry} {recent : List Nat} {k : Nat}
    (hnodup : (es.map CacheEntry.key).Nodup)
    (hrecDup : recent.Nodup)
    (hkRec : k ∈ recent)
    (hnotIn : ∀ e ∈ es, e.key ≠ k) :
    (es.filter (fun e => recent.contains e.key)).length + 1 ≤ recent.length := by
  have hsub : ∀ x ∈ (es.filter (fun e => recent.contains e.key)).map CacheEntry.key,
      x ∈ recent.filter (fun y => y != k) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    have ⟨heMem, heRec⟩ := List.mem_filter.mp he
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp heRec, by simp [hnotIn e heMem]⟩
  have hndKeys : ((es.filter (fun e => recent.contains e.key)).map CacheEntry.key).Nodup := by
    have hsublist := List.filter_sublist (p := fun e => recent.contains e.key) (l := es)
    exact hnodup.sublist (hsublist.map CacheEntry.key)
  have hle : ((es.filter (fun e => recent.contains e.key)).map CacheEntry.key).length ≤
      (recent.filter (fun y => y != k)).length :=
    nodup_length_le_of_subset hndKeys hsub
  have hremLen : (recent.filter (fun y => y != k)).length + 1 = recent.length := by
    clear hsub hndKeys hle hnotIn hnodup es
    induction recent with
    | nil => cases hkRec
    | cons r rs ih =>
      simp only [List.nodup_cons] at hrecDup
      rcases hrecDup with ⟨hrNotIn, hrsNodup⟩
      rcases List.mem_cons.mp hkRec with rfl | hkRs
      · have hfilt : rs.filter (fun y => y != k) = rs := by
          rw [List.filter_eq_self]
          intro y hy
          simp only [bne_iff_ne, ne_eq]
          intro heq
          exact hrNotIn (heq ▸ hy)
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          hfilt, List.length_cons]
      · have hne : r ≠ k := fun heq => hrNotIn (heq ▸ hkRs)
        simp only [List.filter_cons, bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte,
          List.length_cons]
        have := ih hrsNodup hkRs
        omega
  simp only [List.length_map] at hle
  omega

theorem protected_immediately_admissible {s : CacheState} {k : Nat}
    (hwf : WellFormed s) (hcap : nonRecentCount s ≤ 1) (hkRec : k ∈ s.recent) :
    resident s k ∨ canGrow s k = true := by
  cases hhk : hasKey s.entries k with
  | true => exact Or.inl ((hasKey_iff s.entries k).mp hhk)
  | false =>
    right
    have hnot : ∀ e ∈ s.entries, e.key ≠ k := (hasKey_false_iff s.entries k).mp hhk
    have hrecLen := filter_in_recent_le hwf.uniqueKeys hwf.recentDup hkRec hnot
    have hpart := count_partition s.entries s.recent
    have hrecCap := hwf.recentCap
    have hlimPos := hwf.limitPos
    unfold nonRecentCount at hcap
    have hlt : s.entries.length < s.limit := by omega
    unfold canGrow
    have hnotGe : ¬(s.entries.length ≥ s.limit) := by omega
    simp [hnotGe, hkRec]

end Ghost.RandomX

#print axioms Ghost.RandomX.oldestFree_mem_and_free
#print axioms Ghost.RandomX.oldestFree_lru_unprotected
#print axioms Ghost.RandomX.oldestFree_unprotected_preferred
#print axioms Ghost.RandomX.oldestFree_preserves_recent
#print axioms Ghost.RandomX.oldestFree_lends_older_before_current
#print axioms Ghost.RandomX.init_wellFormed
#print axioms Ghost.RandomX.defaultInit_wellFormed
#print axioms Ghost.RandomX.step_preserves_wellFormed
#print axioms Ghost.RandomX.run_preserves_wellFormed
#print axioms Ghost.RandomX.run_bounded_entries
#print axioms Ghost.RandomX.default_bounded_maxCaches
#print axioms Ghost.RandomX.acquire_hit_deterministic
#print axioms Ghost.RandomX.held_never_evicted
#print axioms Ghost.RandomX.epoch_keys_no_thrash
#print axioms Ghost.RandomX.epoch_boundary_no_thrash
#print axioms Ghost.RandomX.nonRecentCount_le_one_preserved
#print axioms Ghost.RandomX.protected_immediately_admissible
