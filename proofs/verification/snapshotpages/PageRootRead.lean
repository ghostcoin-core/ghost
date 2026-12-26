import PageRootCopy

namespace Ghost.SnapshotPages

inductive RootError where
  | database (code : Nat)
  | width (size : Nat)
  | leaves (error : LeafError)
  deriving DecidableEq

-- The leaf observations and page hash are unchanged between the two
-- programs. Neither depends on storage borrowed from a root iterator.
structure RootStore where
  roots : LeafSource
  leaves : LeafSource
  disk : Bool
  leafError : Nat → Option Nat
  acquire : Nat → Option Nat
  hash : List Bytes → Bytes

abbrev RootResult := Except RootError (List Bytes)

def rebuildRoot (s : RootStore) (count p : Nat) : Except RootError Bytes :=
  match (rangeRead s.leaves s.disk (s.leafError p) (positions count p)).result with
  | .error e => .error (.leaves e)
  | .ok ns => .ok (s.hash (ns.map Note.leaf))

def pointRoot (s : RootStore) (count p : Nat) : Except RootError Bytes :=
  if occupied p count = pageLeaves then
    match s.roots.point p with
    | .failed e => .error (.database e)
    | .absent => rebuildRoot s count p
    | .found b => if b.length = hashBytes then .ok b else .error (.width b.length)
  else rebuildRoot s count p

theorem missingRoot (s : RootStore) (count p : Nat) (gap : s.roots.point p = .absent) :
    pointRoot s count p = rebuildRoot s count p := by simp [pointRoot,gap]

theorem shortPageRebuild (s : RootStore) (count p : Nat) (hit : p ∈ rootTail count) :
    pointRoot s count p = rebuildRoot s count p := by
  have short := (tailIsPartial count p hit).2.2.2
  simp [pointRoot,Nat.ne_of_lt short]

theorem rootLeafRead (s : RootStore) (count p : Nat) (opened : s.leafError p = none)
    (ok : Consistent s.leaves (positions count p)) :
    rebuildRoot s count p = match pointRead s.leaves (positions count p) with
      | .error e => .error (.leaves e)
      | .ok ns => .ok (s.hash (ns.map Note.leaf)) := by
  unfold rebuildRoot
  rw [opened,rangeEquivalent _ _ _ ok]

def beforeRoots (bs : List Bytes) : RootResult → RootResult
  | .ok xs => .ok (bs ++ xs)
  | .error e => .error e

def pointRoots (s : RootStore) (count : Nat) : List Nat → RootResult
  | [] => .ok []
  | p::ps =>
    match pointRoot s count p with
    | .error e => .error e
    | .ok b => beforeRoots [b] (pointRoots s count ps)

-- A deferred continuation is entered only after a complete batch. A gap
-- sends the entire unread suffix, including the current page, to point reads.
def resumeRoots (s : RootStore) (count : Nat) (tail : List Nat) (next : Unit → RootResult)
    (batch : RootBatch) : RootResult :=
  beforeRoots batch.values <|
    match batch.failure with
    | some e => .error (.database e)
    | none =>
      match batch.pending with
      | [] => next ()
      | p::ps => pointRoots s count ((p::ps) ++ tail)

theorem resumeCopied (s : RootStore) (count : Nat) (tail : List Nat) (next : Unit → RootResult)
    (batch : RootBatch) (p : Nat) (b : Bytes) :
    resumeRoots s count tail next (copiedRoot p b batch) =
      beforeRoots [b] (resumeRoots s count tail next batch) := by
  simp only [resumeRoots,copiedRoot]
  generalize (match batch.failure with
    | some e => Except.error (.database e : RootError)
    | none =>
      match batch.pending with
      | [] => next ()
      | i::is => pointRoots s count ((i::is) ++ tail)) = result
  cases result <;> rfl

-- Only accepted values and reported I/O failures need to agree. A missing
-- answer or malformed width is always retried at the same page number.
def RootAgreement (s : RootStore) (count : Nat) :=
  ∀ p < fullRoots count, rootProbe s.roots p ≠ .absent →
    rootProbe s.roots p = s.roots.point p

theorem rootBatchEquivalent (s : RootStore) (count : Nat) (ps tail : List Nat)
    (next : Unit → RootResult) (agree : RootAgreement s count)
    (full : ∀ p ∈ ps, p < fullRoots count)
    (later : next () = pointRoots s count tail) :
    resumeRoots s count tail next (copyRoots s.roots ps) = pointRoots s count (ps ++ tail) := by
  induction ps with
  | nil =>
    simp [resumeRoots,copyRoots,later]
    cases pointRoots s count tail <;> rfl
  | cons p ps ih =>
    have live := full p (by simp)
    have whole := (storedPage _ _).mp live
    have eq := agree p live
    have rest := ih (fun j hj => full j (by simp [hj]))
    cases h : rootProbe s.roots p with
    | absent =>
      simp [copyRoots,h,resumeRoots]
      cases pointRoots s count (p::(ps ++ tail)) <;> rfl
    | failed e =>
      have point : s.roots.point p = .failed e := (eq (by simp [h])).symm.trans h
      simp [copyRoots,h,resumeRoots,beforeRoots,pointRoots,pointRoot,whole,point]
    | found b =>
      have point : s.roots.point p = .found b := (eq (by simp [h])).symm.trans h
      have size := ((rootHit _ _ _).mp h).2
      simp [copyRoots,h,resumeCopied,rest,pointRoots,pointRoot,whole,point,size]

def runRootBatches (s : RootStore) (count : Nat) (tail : List Nat) : List (List Nat) → RootResult
  | [] => pointRoots s count tail
  | ps::rest =>
    match s.acquire (ps.headD 0) with
    | some e => .error (.database e)
    | none => resumeRoots s count (rest.flatten ++ tail)
        (fun _ => runRootBatches s count tail rest) (copyRoots s.roots ps)

theorem rootAcquireFailure (s : RootStore) (count : Nat) (tail ps : List Nat)
    (rest : List (List Nat)) (e : Nat) (failure : s.acquire (ps.headD 0) = some e) :
    runRootBatches s count tail (ps::rest) = .error (.database e) := by
  simp only [runRootBatches,failure]

theorem allRootBatches (s : RootStore) (count : Nat) (tail : List Nat)
    (batches : List (List Nat)) (agree : RootAgreement s count)
    (opened : ∀ ps ∈ batches, s.acquire (ps.headD 0) = none)
    (full : ∀ p ∈ batches.flatten, p < fullRoots count) :
    runRootBatches s count tail batches = pointRoots s count (batches.flatten ++ tail) := by
  induction batches with
  | nil => rfl
  | cons ps rest ih =>
    have head := opened ps (by simp)
    have live : ∀ p ∈ ps, p < fullRoots count := fun p hp => full p (by simp [hp])
    have later := ih (fun q hq => opened q (by simp [hq])) (fun p hp => full p (by simp [hp]))
    simp only [runRootBatches,head,List.flatten_cons,List.append_assoc]
    exact rootBatchEquivalent _ _ _ _ _ agree live later

def pageRoots (s : RootStore) (count : Nat) : RootResult :=
  if scanEligible (fullRoots count) s.disk && fullRoots count ≤ 2^32 then
    runRootBatches s count (rootTail count) (rootWindows count)
  else pointRoots s count (List.range (pageCount count))

theorem smallRootTable (s : RootStore) (count : Nat) (point : fullRoots count < 8 ∨ s.disk = false) :
    pageRoots s count = pointRoots s count (List.range (pageCount count)) := by
  have skip : scanEligible (fullRoots count) s.disk ≠ true := by
    intro h
    obtain ⟨large,disk⟩ := (scanRoute _ _).mp h
    rcases point with small | wrapped
    · omega
    · simp [wrapped] at disk
  simp [pageRoots,skip]

theorem pageRootsEquivalent (s : RootStore) (count : Nat)
    (agree : RootAgreement s count)
    (opened : ∀ ps ∈ rootWindows count, s.acquire (ps.headD 0) = none) :
    pageRoots s count = pointRoots s count (List.range (pageCount count)) := by
  have full : ∀ p ∈ (rootWindows count).flatten, p < fullRoots count := by simp [rootPrefix]
  unfold pageRoots
  split
  · rw [allRootBatches _ _ _ _ agree opened full,rootCoverage]
  · rfl

theorem firstRootFailure (s : RootStore) (count : Nat)
    (agree : RootAgreement s count)
    (opened : ∀ ps ∈ rootWindows count, s.acquire (ps.headD 0) = none)
    (pre post : List Nat) (p : Nat) (failure : RootError)
    (order : List.range (pageCount count) = pre ++ p::post)
    (prior : ∀ i ∈ pre, ∃ b, pointRoot s count i = .ok b)
    (failed : pointRoot s count p = .error failure) :
    pageRoots s count = .error failure := by
  rw [pageRootsEquivalent _ _ agree opened,order]
  clear order
  induction pre with
  | nil => simp [pointRoots,failed]
  | cons i is ih =>
    obtain ⟨b,ok⟩ := prior i (by simp)
    have rest := ih (fun j h => prior j (by simp [h]))
    simp [pointRoots,ok,rest,beforeRoots]

#print axioms missingRoot
#print axioms shortPageRebuild
#print axioms rootLeafRead
#print axioms resumeCopied
#print axioms rootBatchEquivalent
#print axioms rootAcquireFailure
#print axioms allRootBatches
#print axioms smallRootTable
#print axioms pageRootsEquivalent
#print axioms firstRootFailure

end Ghost.SnapshotPages
