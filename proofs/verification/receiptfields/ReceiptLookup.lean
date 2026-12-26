import ReceiptReaders

namespace Ghost.ReceiptFields

def first (key i : Nat) : List Receipt → Option (Nat × Receipt)
  | [] => none
  | r :: rs =>
    if r.hash = key then some (i,r) else first key (i+1) rs

-- ReadReceipt uses a transaction lookup number, the canonical hash
-- at that number and a present header before examining full receipts.
def lookup (indexed canonical header : Bool) (key : Nat) (read : Option (List Receipt)) :=
  if indexed && canonical && header then read.bind (first key 0) else none

theorem firstHit (key i : Nat) (before after : List Receipt) (r : Receipt)
    (earlier : ∀ p ∈ before, p.hash ≠ key) (hit : r.hash = key) :
    first key i (before ++ r :: after) = some (i + before.length,r) := by
  induction before generalizing i with
  | nil => simp [first,hit]
  | cons p ps ih =>
    have miss := earlier p (by simp)
    have rest := ih (i+1) (fun _ h => earlier _ (List.mem_cons_of_mem _ h))
    simp only [List.cons_append, first, if_neg miss, List.length_cons, rest]
    congr 2
    omega

theorem firstOnly {key i j : Nat} {rs : List Receipt} {r : Receipt}
    (ok : first key i rs = some (j,r)) :
    ∃ before after, rs = before ++ r :: after ∧
      j = i + before.length ∧ r.hash = key ∧ ∀ p ∈ before, p.hash ≠ key := by
  induction rs generalizing i with
  | nil => simp [first] at ok
  | cons p ps ih =>
    by_cases matchKey : p.hash = key
    · simp [first, matchKey] at ok
      obtain ⟨rfl, rfl⟩ := ok
      exact ⟨[],ps,rfl,rfl,matchKey, by simp⟩
    simp [first,matchKey] at ok
    obtain ⟨before,after,rfl,pos,hit,miss⟩ := ih ok
    refine ⟨p :: before,after,rfl,?_,hit,?_⟩
    · simp only [List.length_cons]
      omega
    · intro q mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact matchKey
      exact miss _ rest

theorem lookupIff (indexed canonical header : Bool) (key : Nat)
    (read : Option (List Receipt)) (j : Nat) (r : Receipt) :
    lookup indexed canonical header key read = some (j,r) ↔
      indexed = true ∧ canonical = true ∧ header = true ∧
      ∃ before after, read = some (before ++ r :: after) ∧
        j = before.length ∧ r.hash = key ∧ ∀ p ∈ before, p.hash ≠ key := by
  constructor
  · intro ok
    unfold lookup at ok
    split at ok
    · rename_i gates
      simp only [Bool.and_eq_true] at gates
      cases read with
      | none => contradiction
      | some rs =>
        obtain ⟨before,after,rfl,pos,hit,miss⟩ := firstOnly (rs := rs) ok
        exact ⟨gates.1.1,gates.1.2,gates.2,before,after,rfl,by omega,hit,miss⟩
    contradiction
  · rintro ⟨rfl,rfl,rfl,before,after,rfl,rfl,hit,miss⟩
    simpa [lookup] using firstHit key 0 before after r miss hit

-- With a canonical entry and header, the first matching transaction
-- determines the returned index and the receipt reconstructed there.
theorem lookupStored (h : Context) (before after : List Pair) (x : Pair)
    (earlier : ∀ y ∈ before, y.1.hash ≠ x.1.hash)
    (valid : ∀ r ∈ (before ++ x :: after).map Prod.snd, normalized r.status) :
    let xs := before ++ x :: after
    lookup true true true x.1.hash
      (readFull h (some (xs.map Prod.fst)) (some ((xs.map Prod.snd).map persist))) =
        some (before.length, line h (finish initial before) x) := by
  dsimp only
  rw [readBack h _ valid, walkAppend, walk]
  apply (lookupIff _ _ _ _ _ _ _).mpr
  refine ⟨rfl,rfl,rfl,_,_,rfl,(receipts h initial before).1.symm,rfl,?_⟩
  intro r mem eq
  have present : x.1.hash ∈ (walk h initial before).map Receipt.hash :=
    List.mem_map.mpr ⟨r,mem,eq⟩
  rw [(receipts h initial before).2.2.1] at present
  obtain ⟨p,found,hit⟩ := List.mem_map.mp present
  exact earlier p found hit

theorem lookupLog (h : Context) (before after : List Pair) (tx : Tx) (s : Status) (total : Nat)
    (lo hi : List Payload) (p : Payload) (earlier : ∀ y ∈ before, y.1.hash ≠ tx.hash)
    (valid : ∀ r ∈ (before ++ ((tx,⟨s,total,lo ++ p :: hi⟩) : Pair) :: after).map Prod.snd,
      normalized r.status) :
    let xs := before ++ ((tx,⟨s,total,lo ++ p :: hi⟩) : Pair) :: after
    let hit := lookup true true true tx.hash
      (readFull h (some (xs.map Prod.fst)) (some ((xs.map Prod.snd).map persist)))
    hit.bind (fun row => row.2.logs[lo.length]?) =
      some ⟨p,h.number,h.hash,tx.hash,before.length,
        ((bodies before).length + lo.length) % width,false⟩ := by
  have found := lookupStored h before after (tx,⟨s,total,lo ++ p :: hi⟩) earlier valid
  dsimp only at found ⊢
  rw [found]
  simp only [Option.bind_some, line, nodeReceipt, stampAt, (positions initial before).1,
    (positions initial before).2]
  simp [initial]

end Ghost.ReceiptFields

#print axioms Ghost.ReceiptFields.firstHit
#print axioms Ghost.ReceiptFields.firstOnly
#print axioms Ghost.ReceiptFields.lookupIff
#print axioms Ghost.ReceiptFields.lookupStored
#print axioms Ghost.ReceiptFields.lookupLog
