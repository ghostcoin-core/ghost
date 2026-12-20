import Wire

/- One branch at a time. A successful proof supplies an opening through
   its witness trace. The public transaction supplies its own marker.
   The link between the two is a conclusion. -/
namespace Ghost.Opening

inductive Kind where
  | coinV2
  | dataV2
  deriving DecidableEq

def plan : Kind → Plan
  | .coinV2 => coin
  | .dataV2 => data

def address : Kind → Spend.Address
  | .coinV2 => Spend.coinAccount
  | .dataV2 => Spend.dataAccount

structure Input where
  network : Network
  kind : Kind
  body : Bytes 178
  value : Nat

def Input.slot (K : Hash) (a : Input) : Spend.Slot :=
  (address a.kind, word (markerOf K (plan a.kind) a.body))

structure Use where
  action : Spend.Action
  packet : Packet
  witness : Trace

def Use.kind (u : Use) : Kind :=
  match u.action with
  | .coin => .coinV2
  | .release | .revoke => .dataV2

def Use.input (u : Use) : Input :=
  ⟨u.packet.network, u.kind, fingerprint (plan u.kind) u.witness,
    match u.kind with
    | .coinV2 => amount (hidden u.witness coin.commitmentRow)
    | .dataV2 => reserve⟩

def Use.win (u : Use) : Spend.Spend := ⟨u.action, u.packet.marker⟩

-- The proof system must supply a satisfying trace for an accepted
-- statement, including the public digest equations of the marker.
-- This condition never identifies the input with a supplied marker.
def CoinVerified (K : Hash) (x : Packet) (t : Trace) : Prop :=
  Header x coinType coinVersion ∧
  PublishedMarker K coin t (x.publicAt coinRoute) 79 ∧
  Satisfies (x.publicAt coinRoute) t

def DataVerified (K : Hash) (x : Packet) (t : Trace) (purpose : Nat) : Prop :=
  Header x dataType dataVersion ∧ x.byte nodePurpose = purpose ∧
  x.out = 0 ∧ x.fee ≤ nodeReserve ∧
  PublishedMarker K data t (x.publicAt dataRoute) 79

def Verified (K : Hash) (u : Use) : Prop :=
  match u.action with
  | .coin => CoinVerified K u.packet u.witness
  | .release => DataVerified K u.packet u.witness nodeRelease
  | .revoke => DataVerified K u.packet u.witness nodeRevoke

theorem charged {K u} (h : Verified K u) : u.win.slot = u.input.slot K := by
  obtain ⟨act,x,t⟩ := u
  cases act with
  | coin =>
    exact congrArg (Prod.mk Spend.coinAccount)
      (connectMarker coinFits x coinMarkerRoute h.2.1)
  | release | revoke =>
    exact congrArg (Prod.mk Spend.dataAccount)
      (connectMarker dataFits x dataMarkerRoute h.2.2.2.2)

theorem sameSlot {K a b} (ha : Verified K a) (hb : Verified K b) (h : a.input = b.input) :
    a.win.slot = b.win.slot := by
  rw [charged ha, charged hb, h]

-- A commit, read-only holding check, refusal or reverted update leaves
-- this projection unchanged. An intervening operation may affect other
-- state. Only persistence of a nonzero target slot is required.
inductive Entry where
  | commit
  | holding (context : Packet)
  | refused (u : Use)
  | reverted (u : Use)
  | attempt (u : Use)
  | intervening (after : Spend.Store)

def Entry.event : Entry → Spend.Event
  | .attempt u => .attempt u.win
  | .refused u => .refused u.win
  | .reverted u => .reverted u.win
  | _ => .commit

def Entry.apply (s : Spend.Store) : Entry → Spend.Store × Option Use
  | .intervening after => (after, none)
  | .attempt u =>
    match Spend.markSpent s u.win.slot with
    | none => (s, none)
    | some wrote => (wrote, some u)
  | _ => (s, none)

-- The output list is computed, never supplied by a caller. An attempt
-- represents a reveal passing all the other checks. A discarded attempt
-- has its own event even if it completed a provisional write.
def replay (s : Spend.Store) : List Entry → Spend.Store × List Use
  | [] => (s, [])
  | e :: es =>
    let result := e.apply s
    let rest := replay result.1 es
    (rest.1, result.2.toList ++ rest.2)

def Stable (p : Spend.Slot) (s : Spend.Store) : List Entry → Prop
  | [] => True
  | e :: es =>
    (∀ after, e = .intervening after → Spend.used s p ≤ Spend.used after p) ∧
    Stable p (e.apply s).1 es

def Sound (K : Hash) (es : List Entry) : Prop :=
  ∀ u, Entry.attempt u ∈ es → Verified K u

theorem rollback (s : Spend.Store) (u : Use) (x : Packet) (es : List Entry) :
    replay s (.commit :: .holding x :: .reverted u :: .refused u :: es) = replay s es := by
  simp [replay, Entry.apply]

-- The projected spend theorem and the witness-level history count
-- exactly the same wins, in order, even with unrelated intervening writes.
theorem recorded {p s es} (h : Stable p s es) :
    Spend.Recorded p s (es.map Entry.event) ((replay s es).2.map Use.win) (replay s es).1 := by
  induction es generalizing s with
  | nil => exact Spend.Recorded.done s
  | cons e es ih =>
    obtain ⟨keep,rest⟩ := h
    have tail := ih rest
    cases e with
    | commit | holding | refused | reverted =>
      exact Spend.Recorded.skip rfl (Nat.le_refl _) tail
    | intervening after => exact Spend.Recorded.skip rfl (keep after rfl) tail
    | attempt u =>
      cases m : Spend.markSpent s u.win.slot with
      | none =>
        simp only [replay, Entry.apply, m, Option.toList_none, List.nil_append, List.map_cons] at tail ⊢
        exact Spend.Recorded.skip (by simp [Entry.event, Spend.step, m]) (Nat.le_refl _) tail
      | some wrote =>
        simp only [replay, Entry.apply, m, Option.toList_some, List.cons_append, List.nil_append,
          List.map_cons] at tail ⊢
        exact Spend.Recorded.accept (by simp [Entry.event, Spend.step, m]) (Nat.le_refl _) tail

theorem retainedAttempt {u s es} (h : u ∈ (replay s es).2) : Entry.attempt u ∈ es := by
  induction es generalizing s with
  | nil => contradiction
  | cons e es ih =>
    simp only [replay, List.mem_append] at h
    rcases h with h | h
    · apply List.mem_cons.mpr
      left
      cases e <;> simp only [Entry.apply] at h <;> try contradiction
      case attempt a =>
        split at h
        · contradiction
        · simpa using h
    · exact List.mem_cons_of_mem e (ih h)

theorem verifiedWin {K s es u} (sound : Sound K es) (h : u ∈ (replay s es).2) :
    Verified K u := sound u (retainedAttempt h)


-- Comparing finite byte strings requires no identity oracle.
private def equalBytes {n : Nat} {α : Type} [DecidableEq α]
    (a b : Fin n → α) : Decidable (a = b) :=
  if h : ∀ i, a i = b i then isTrue (funext h) else isFalse (fun e => h (congrFun e))

instance : DecidableEq Input := fun a b =>
  let _ : DecidableEq (Bytes 178) := equalBytes
  let _ : DecidableEq Network := equalBytes
  match a, b with
  | ⟨n,k,f,v⟩, ⟨n',k',f',v'⟩ =>
    if h : n = n' ∧ k = k' ∧ f = f' ∧ v = v' then isTrue (by simp [h])
    else isFalse (by simp [h])

def uses (a : Input) (wins : List Use) : List Use :=
  wins.filter (fun u => decide (u.input = a))

theorem memUses {u : Use} {a : Input} {xs : List Use} :
    u ∈ uses a xs ↔ u ∈ xs ∧ u.input = a := by simp [uses]

theorem coverage {K} (a : Input) (wins : List Use)
    (verified : ∀ u ∈ wins, Verified K u) :
    (uses a wins).length ≤ ((wins.map Use.win).map Spend.Spend.slot).count (a.slot K) := by
  induction wins with
  | nil => simp [uses]
  | cons u us ih =>
    have tail := ih (fun x hx => verified x (List.mem_cons_of_mem u hx))
    unfold uses at *
    by_cases h : u.input = a
    · have slot := (charged (verified u List.mem_cons_self)).trans (congrArg (Input.slot K) h)
      simp only [List.filter_cons, h, decide_true, if_true, List.length_cons,
        List.map_cons, slot, List.count_cons_self]
      exact Nat.add_le_add_right tail 1
    · simp only [List.filter_cons, decide_eq_true_eq, if_neg h, List.map_cons]
      by_cases same : u.win.slot = a.slot K
      · rw [same, List.count_cons_self]; omega
      · rw [List.count_cons_of_ne same]; exact tail

/-- The single-use guarantee is for the opening itself. Neither a claimed
    correspondence to a marker nor a separately annotated list of wins
    appears among its hypotheses. -/
theorem onePerOpening {K s es} (a : Input) (sound : Sound K es)
    (stable : Stable (a.slot K) s es) :
    Spend.used s (a.slot K) + (uses a (replay s es).2).length ≤ 1 := by
  have covered := coverage a (replay s es).2 (fun _ h => verifiedWin sound h)
  exact Nat.le_trans (Nat.add_le_add_left covered _) (Spend.recordedOnce (recorded stable))

theorem previouslyUsed {K s es} (a : Input) (sound : Sound K es)
    (stable : Stable (a.slot K) s es) (spent : s (a.slot K) ≠ 0) :
    uses a (replay s es).2 = [] := by
  have bound := onePerOpening a sound stable
  rw [Spend.used, if_neg spent] at bound
  exact List.eq_nil_of_length_eq_zero (by omega)

-- Distinct retained uses are impossible even if their requested effects
-- or recipient bytes differ. The length bound also rules out two copies
-- of exactly the same request.
theorem uniqueWin {K s es u v} (sound : Sound K es) (stable : Stable (u.input.slot K) s es)
    (hu : u ∈ (replay s es).2) (hv : v ∈ (replay s es).2) (same : u.input = v.input) : u = v := by
  have a := memUses.mpr (And.intro hu (rfl : u.input = u.input))
  have b := memUses.mpr ⟨hv, same.symm⟩
  have bound := onePerOpening u.input sound stable
  cases h : uses u.input (replay s es).2 with
  | nil => rw [h] at a; contradiction
  | cons y ys =>
    rw [h] at bound a b
    cases ys with
    | nil => exact (List.mem_singleton.mp a).trans (List.mem_singleton.mp b).symm
    | cons => simp only [List.length_cons] at bound; omega

theorem dataExclusive {K s es} (a : Input) (sound : Sound K es)
    (stable : Stable (a.slot K) s es) :
    let actions := (uses a (replay s es).2).map Use.action
    ¬ (Spend.Action.release ∈ actions ∧ Spend.Action.revoke ∈ actions) := by
  dsimp only
  rintro ⟨released, revoked⟩
  obtain ⟨u,hu,r⟩ := List.mem_map.mp released
  obtain ⟨v,hv,w⟩ := List.mem_map.mp revoked
  obtain ⟨hu',eu⟩ := memUses.mp hu
  obtain ⟨hv',ev⟩ := memUses.mp hv
  rw [←eu] at stable
  have h := uniqueWin sound stable hu' hv' (eu.trans ev.symm)
  rw [h,w] at r
  contradiction

theorem claimExcludesPayout {K s es} (a : Input) (sound : Sound K es)
    (stable : Stable (a.slot K) s es) :
    let wins := uses a (replay s es).2
    ¬ ((∃ u ∈ wins, u.action = .coin ∧ u.packet.out = 0) ∧
       (∃ v ∈ wins, v.action = .coin ∧ 0 < v.packet.out)) := by
  dsimp only
  rintro ⟨⟨u,hu,_,zero⟩,v,hv,_,paid⟩
  obtain ⟨hu',eu⟩ := memUses.mp hu
  obtain ⟨hv',ev⟩ := memUses.mp hv
  rw [←eu] at stable
  have h := uniqueWin sound stable hu' hv' (eu.trans ev.symm)
  rw [←h, zero] at paid
  omega

end Ghost.Opening
#print axioms Ghost.Opening.charged
#print axioms Ghost.Opening.sameSlot
#print axioms Ghost.Opening.rollback
#print axioms Ghost.Opening.recorded
#print axioms Ghost.Opening.retainedAttempt
#print axioms Ghost.Opening.coverage
#print axioms Ghost.Opening.onePerOpening
#print axioms Ghost.Opening.previouslyUsed
#print axioms Ghost.Opening.uniqueWin
#print axioms Ghost.Opening.dataExclusive
#print axioms Ghost.Opening.claimExcludesPayout
