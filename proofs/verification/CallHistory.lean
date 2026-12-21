import Calls

namespace Ghost.Opening
open Journal

abbrev CallsChecked (K : Hash) (w : Watch) (cs : List Call) :=
  ∀ c ∈ cs, Call.Checked K w c

def receipts (f : Frame Notice) : List Call → Frame Notice × List Use
  | [] => (f, [])
  | c :: cs =>
    let rest := receipts (c.execute f).1 cs
    (rest.1, (c.winner f).toList ++ rest.2)

def notices (f : Frame Notice) : List Call → List (Spend.Word × Notice)
  | [] => []
  | c :: cs =>
    let (next,accepted) := c.execute f
    let tail := notices next cs
    if accepted then (c.tx,c.notice) :: tail else tail

theorem emittedCount {K w cs} (ok : CallsChecked K w cs) (f : Frame Notice) :
    (receipts f cs).1.view.count = f.view.count + (notices f cs).length := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    have one := (logOutcome (ok c List.mem_cons_self).1 f).1
    have rest := ih (fun x h => ok x (List.mem_cons_of_mem c h)) (c.execute f).1
    simp only [receipts,rest,notices,one]
    cases success : (c.execute f).2 <;> simp <;> omega

theorem checkedReplay {K w cs} (ok : CallsChecked K w cs) (f : Frame Notice) :
    replay (f.markers w) (cs.map Call.entry) =
      ((receipts f cs).1.markers w,(receipts f cs).2) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    have one := mirror (ok c List.mem_cons_self).1 f
    have rest := ih (fun x h => ok x (List.mem_cons_of_mem c h)) (c.execute f).1
    simp only [List.map_cons, replay, one, rest, receipts]

theorem checkedSound {K w cs} (ok : CallsChecked K w cs) : Sound K (cs.map Call.entry) := by
  intro u win
  obtain ⟨c,mem,source⟩ := List.mem_map.mp win
  unfold Call.entry at source
  cases h : c.request with
  | deposit => simp [h] at source
  | spend v =>
    have good := (ok c mem).2 v h
    cases ha : c.admitted <;> cases hk : c.keep <;> cases hc : c.ok <;>
      simp [h,ha,hk,hc] at source
    exact source ▸ good ha

theorem checkedStable (cs : List Call) (p : Spend.Slot) (s : Spend.Store) :
    Stable p s (cs.map Call.entry) := by
  induction cs generalizing s with
  | nil => trivial
  | cons c cs ih =>
    refine ⟨?_,ih _⟩
    intro _ imp
    unfold Call.entry at imp
    split at imp <;> simp_all
    split at imp <;> simp_all
    split at imp <;> contradiction

-- Check the whole retained log, including transaction identifiers,
-- preserved history, global indices and ordering within a transaction.
def addNotices (start : Observation Notice) (out : List (Spend.Word × Notice)) :=
  out.foldl (fun s n => s.log n.1 n.2) start

theorem emittedLogs {K w cs} (ok : CallsChecked K w cs) (f : Frame Notice)
    (seed : Observation Notice) (count : seed.count = f.view.count)
    (logs : seed.logs = f.view.logs) :
    (receipts f cs).1.view.logs = (addNotices seed (notices f cs)).logs := by
  induction cs generalizing f seed with
  | nil => exact logs.symm
  | cons c cs ih =>
    have one := logOutcome (ok c List.mem_cons_self).1 f
    have tail := ih (fun x h => ok x (List.mem_cons_of_mem c h)) (c.execute f).1
    cases flag : (c.execute f).2
    · simp only [receipts,notices,flag,Bool.false_eq_true,if_false]
      apply tail
      · simp [one.1,flag,count]
      · funext id; simp [one.2,flag,logs]
    · simp only [receipts,notices,flag,ite_true]
      apply tail (seed.log c.tx c.notice)
      · simp [Observation.log,one.1,flag,count]
      · funext id; simp [Observation.log,one.2,flag,count,logs]

theorem journalOnce {K w cs} (ok : CallsChecked K w cs) (f : Frame Notice)
    (a : Input) (seen : w.raw (a.slot K)) :
    Spend.used (fun p => f.view.get (.storage p)) (a.slot K) +
      (uses a (receipts f cs).2).length ≤ 1 := by
  have bound := onePerOpening a (checkedSound ok) (checkedStable cs (a.slot K) (f.markers w))
  rw [checkedReplay ok] at bound
  simpa [Spend.used,Frame.markers,seen] using bound

theorem journalCommitment {K w cs} (ok : CallsChecked K w cs) (f : Frame Notice)
    {a : Input} (canon : a.canonical) (seen : w.raw (a.slot K))
    (binding : ∀ u ∈ (receipts f cs).2, Matches K u.input a → OpeningBinding K u.input a) :
    Spend.used (fun p => f.view.get (.storage p)) (a.slot K) +
      (chargedTo K a (receipts f cs).2).length ≤ 1 := by
  have h := onePerCommitment canon (checkedSound ok) (checkedStable cs _ (f.markers w))
  rw [checkedReplay ok] at h
  simpa [Spend.used,Frame.markers,seen] using h binding

theorem singleProjection (c : Call) (s : Spend.Store) :
    Spend.step s c.entry.event =
      (c.entry.apply s).2.map (fun u => (u.win,(c.entry.apply s).1)) ∧
    ((c.entry.apply s).2 = none → (c.entry.apply s).1 = s) := by
  have plain : ∀ t, c.entry ≠ .intervening t := by
    intro t impossible
    unfold Call.entry at impossible
    split at impossible <;> try contradiction
    split at impossible <;> try contradiction
    split at impossible <;> contradiction
  cases h : c.entry with
  | intervening t => exact False.elim (plain t h)
  | attempt u =>
    cases m : Spend.markSpent s u.win.slot <;>
      simp [Entry.event,Entry.apply,Spend.step,m]
  | _ => exact ⟨rfl,fun _ => rfl⟩

theorem ordinaryReplay (cs : List Call) (s : Spend.Store) :
    let es := cs.map Call.entry
    Spend.run s (es.map Entry.event) = ((replay s es).1,(replay s es).2.map Use.win) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨eq,no⟩ := singleProjection c s
    cases h : (c.entry.apply s).2 with
    | none =>
      simp only [List.map_cons,Spend.run,replay,eq,h,no h,Option.map_none,
        Option.toList_none,List.nil_append]
      exact ih s
    | some u =>
      simp only [List.map_cons,Spend.run,replay,eq,h,Option.map_some,
        Option.toList_some,List.cons_append,List.nil_append,ih]

-- Count *all* retained writes to this exact physical slot. An empty key
-- can only become occupied through a retained reveal in this fragment.
theorem markerExact {K w cs} (ok : CallsChecked K w cs) (f : Frame Notice)
    {p} (seen : w.raw p) :
    Spend.used (fun q => f.view.get (.storage q)) p +
       (((receipts f cs).2.map Use.win).map Spend.Spend.slot).count p =
    Spend.used (fun q => (receipts f cs).1.view.get (.storage q)) p := by
  have count := Spend.accounting (f.markers w) ((cs.map Call.entry).map Entry.event) p
  rw [ordinaryReplay cs _,checkedReplay ok] at count
  simpa [Spend.used,Frame.markers,seen] using count

theorem positiveUsed (s : Spend.Store) (p : Spend.Slot) :
    0 < Spend.used s p ↔ s p ≠ 0 := by
  unfold Spend.used
  split <;> simp_all

theorem usedExactly {K w cs} (ok : CallsChecked K w cs) (f : Frame Notice)
    {p} (seen : w.raw p) :
    (receipts f cs).1.view.get (.storage p) ≠ 0 ↔
      f.view.get (.storage p) ≠ 0 ∨ ∃ u ∈ (receipts f cs).2, u.win.slot = p := by
  let keys := ((receipts f cs).2.map Use.win).map Spend.Spend.slot
  have support : 0 < keys.count p ↔ ∃ u ∈ (receipts f cs).2, u.win.slot = p := by
    rw [List.count_pos_iff]
    simp [keys]
  rw [← support]
  have eq := markerExact ok f seen
  have before := positiveUsed (fun q => f.view.get (.storage q)) p
  have after := positiveUsed (fun q => (receipts f cs).1.view.get (.storage q)) p
  rw [← after, ← before, ← eq]
  exact (show ∀ a b : Nat, 0 < a + b ↔ 0 < a ∨ 0 < b by omega) _ _

theorem journalBudget {K w cs} (ok : CallsChecked K w cs) (f : Frame Notice)
    (a : Input) :
    let wins := uses a (receipts f cs).2
    (wins.map Use.gross).sum = wins.length * a.value ∧ (wins.map Use.gross).sum ≤ a.value := by
  have bound := oneInputBudget a (checkedSound ok) (checkedStable cs _ (f.markers w))
  rw [checkedReplay ok] at bound
  exact ⟨bound.1,bound.2.1⟩


end Ghost.Opening
#print axioms Ghost.Opening.emittedCount
#print axioms Ghost.Opening.checkedReplay
#print axioms Ghost.Opening.checkedSound
#print axioms Ghost.Opening.checkedStable
#print axioms Ghost.Opening.emittedLogs
#print axioms Ghost.Opening.journalOnce
#print axioms Ghost.Opening.journalCommitment
#print axioms Ghost.Opening.singleProjection
#print axioms Ghost.Opening.ordinaryReplay
#print axioms Ghost.Opening.markerExact
#print axioms Ghost.Opening.usedExactly
#print axioms Ghost.Opening.journalBudget
#print axioms Ghost.Opening.positiveUsed
