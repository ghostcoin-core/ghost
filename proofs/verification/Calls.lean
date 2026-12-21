import Isolation
import Change

/- Projection of ordinary calls, in execution order on one branch.
   The retained sequence comes from the result of each call. A separate
   replay checks the proposed calls without using their claimed outcomes. -/
namespace Ghost.Opening
open Journal

inductive Request where
  | deposit (kind : Kind) (leaf : Digest)
  | spend (u : Use)

-- Receipt fields needed for the retained-use and change projections.
-- The encrypted note and inclusion data are not part of this view.
inductive Notice where
  | deposit (kind : Kind) (place : Location) (leaf : Digest)
  | payment (change : ChangeRecord) (recipient amount : Nat)
  | decision (purpose party : Nat) (marker : Spend.Word)

def Request.notice (atPos : Location) : Request → Notice
  | .deposit k leaf => .deposit k atPos leaf
  | .spend u =>
    match u.kind with
    | .coinV2 => .payment (record u atPos) u.packet.recipient u.packet.out
    | .dataV2 => .decision (u.packet.byte nodePurpose) u.packet.recipient u.packet.marker

def Request.use : Request → Option Use
  | .spend u => some u
  | .deposit _ _ => none

def Request.program : Request → Program
  | .deposit .coinV2 _ => coinDeposit
  | .deposit .dataV2 _ => dataDeposit
  | .spend u => match u.kind with
    | .coinV2 => coinSpend
    | .dataV2 => dataSpend

theorem requestChecked (r : Request) : Ordinary r.program := by
  cases r with
  | deposit k _ => cases k <;> simp [Ordinary,Request.program]
  | spend u => cases h : u.kind <;> simp [Ordinary,Request.program,h]

structure Call where
  request : Request
  tx : Spend.Word
  position : Location
  other : Phase → List (Edit Notice)
  failed : Phase → Bool
  admitted : Bool
  keep : Bool

def Call.notice (c : Call) := c.request.notice c.position
def Call.set (c : Call) : WriteSet Notice :=
  ⟨c.tx, c.notice, c.request.use.map (fun u => u.win.slot), c.other, c.failed⟩

def Call.Checked (K : Hash) (w : Watch) (c : Call) :=
  c.set.matches w ∧ (∀ u, c.request = .spend u → c.admitted → Verified K u)

def Call.ok (c : Call) := complete c.request.program c.set.effects

-- The event projection does not inspect the current marker or the
-- output state. It deliberately includes duplicate attempts.
def Call.entry (c : Call) : Entry :=
  match c.request with
  | .deposit _ _ => .commit
  | .spend u =>
    if !c.admitted || !c.ok then .refused u
    else if !c.keep then .reverted u else .attempt u

def Request.free (f : Frame Notice) : Request → Bool
  | .deposit _ _ => true
  | .spend u =>
    decide (f.view.get (.storage u.win.slot) = 0) && decide (u.win.slot.2 ≠ 0)

def Call.execute (c : Call) (f : Frame Notice) : Frame Notice × Bool :=
  if c.admitted && c.request.free f then
    resolve c.request.program c.set.effects f c.keep
  else (f,false)

def Call.succeeds (c : Call) (f : Frame Notice) :=
  c.admitted && c.request.free f && c.keep && c.ok

theorem executedCall (c : Call) (f : Frame Notice) :
    c.execute f =
      if c.succeeds f then (f.apply (Journal.published c.request.program c.set.effects),true)
      else (f,false) := by
  unfold Call.execute Call.succeeds Call.ok
  rw [resolved (requestChecked _)]
  cases c.admitted <;> cases c.request.free f <;> simp

theorem callOutcome (c : Call) (f : Frame Notice) : (c.execute f).2 = c.succeeds f := by
  rw [executedCall]
  cases c.succeeds f <;> rfl

theorem failedCall {c : Call} {f : Frame Notice} (h : (c.execute f).2 = false) :
    (c.execute f).1 = f := by
  rw [callOutcome] at h
  rw [executedCall,h]
  rfl

def Call.winner (c : Call) (f : Frame Notice) : Option Use :=
  if (c.execute f).2 then c.request.use else none

def Call.publish (c : Call) (o : Observation Notice) : Observation Notice :=
  let next := match c.request.use with
    | none => o
    | some u => o.mark u.win.slot
  next.log c.tx c.notice

theorem publishCall {c : Call} {w : Watch} (ok : c.set.matches w) (f : Frame Notice) :
    (c.execute f).1.observe w =
      if c.succeeds f then c.publish (f.observe w) else f.observe w := by
  rw [executedCall]
  cases c.succeeds f with
  | false => rfl
  | true =>
    simp only [ite_true]
    cases step : c.request with
    | deposit k leaf =>
      have p : (Request.deposit k leaf).program = coinDeposit ∨
          (Request.deposit k leaf).program = dataDeposit := by cases k <;> simp [Request.program]
      rw [depositEffects ok p]
      simp [Call.publish,step,Request.use,Call.set]
    | spend u =>
      have p : (Request.spend u).program = coinSpend ∨
          (Request.spend u).program = dataSpend := by cases h : u.kind <;> simp [Request.program,h]
      have k : c.set.key = some u.win.slot := by simp [Call.set,step,Request.use]
      rw [spendEffects ok p f k]
      simp [Call.publish,step,Request.use,Call.set]

theorem logOutcome {c : Call} {w : Watch} (ok : c.set.matches w) (f : Frame Notice) :
    let next := (c.execute f).1.view
    let kept := (c.execute f).2
    next.count = f.view.count + (if kept then 1 else 0) ∧
    ∀ id, next.logs id = if kept && id == c.tx then
      (f.view.count,c.notice) :: f.view.logs id else f.view.logs id := by
  have obs := publishCall ok f
  have count := congrArg Observation.count obs
  have logs := congrArg Observation.logs obs
  dsimp only
  rw [callOutcome]
  cases keep : c.succeeds f <;> cases h : c.request.use <;>
    simp [Call.publish,keep,h,Observation.log,Observation.mark,Frame.observe] at count logs ⊢ <;>
    simp [count,logs]

theorem slotObservation {c : Call} {w : Watch} (ok : c.set.matches w) (f : Frame Notice) :
    (c.execute f).1.markers w =
      match c.winner f with
      | none => f.markers w
      | some u => fun q => if q = u.win.slot then 1 else f.markers w q := by
  have obs := congrArg Observation.markers (publishCall ok f)
  unfold Call.winner
  rw [callOutcome]
  cases keep : c.succeeds f <;> cases h : c.request.use <;>
    simpa [Call.publish,keep,h,Observation.log,Observation.mark,Frame.observe] using obs

theorem mirror {c : Call} {w} (ok : c.set.matches w) (f : Frame Notice) :
    c.entry.apply (f.markers w) = ((c.execute f).1.markers w, c.winner f) := by
  rw [slotObservation ok]
  unfold Call.winner
  rw [callOutcome]
  cases h : c.request with
  | deposit k a =>
    simp [Call.entry,h,Request.use,Entry.apply]
  | spend u =>
    have seen := ok.1 u.win.slot (by simp [Call.set,h,Request.use])
    have stored : f.markers w u.win.slot = f.view.get (.storage u.win.slot) := by
      simp [Frame.markers,seen]
    by_cases good : c.admitted = true ∧ c.keep = true ∧ c.ok = true
    · obtain ⟨a,b,d⟩ := good
      by_cases free : f.view.get (.storage u.win.slot) = 0 <;>
        by_cases nz : u.win.slot.2 = 0 <;>
        simp at free nz <;>
        simp [Call.entry, Call.succeeds, a,b,d,h,Request.free,Request.use,
          Entry.apply, Spend.markSpent,stored,free,nz]
    · cases a : c.admitted <;> cases b : c.keep <;> cases d : c.ok <;>
        simp [Call.entry, Call.succeeds, a,b,d,h,Request.free,Entry.apply] at good ⊢

end Ghost.Opening
#print axioms Ghost.Opening.requestChecked
#print axioms Ghost.Opening.executedCall
#print axioms Ghost.Opening.callOutcome
#print axioms Ghost.Opening.failedCall
#print axioms Ghost.Opening.publishCall
#print axioms Ghost.Opening.logOutcome
#print axioms Ghost.Opening.slotObservation
#print axioms Ghost.Opening.mirror
