import CallStorage
import CallEffects

namespace Ghost.VMCalls

open Ghost.Rollback

variable {gas left counter budget : Nat} {cells after : List Cell} {qs : List StoreCharge}
  {q : Parent} {s : Site} {x : Child} {out : Resume} {mem : List UInt8}

theorem storeFrame (d : Nat) (trace : Stores gas cells left after qs) : FrameGas d gas left := by
  induction trace with
  | done => exact .halt _ _
  | @debit gas middle _ _ _ _ cost _ ih =>
    exact .spend (cost := gas-middle) (VMMemory.paid.mpr ⟨by omega,by omega⟩) ih
  | write _ paid _ ih => exact .spend (VMMemory.paid.mpr ⟨paid,rfl⟩) ih

-- The parent holds some gas outside the callee. Adding that unchanged
-- amount preserves the successful storage debits, including the sentry.
theorem addRetained (held : Nat) (trace : Stores gas cells left after qs) :
    Stores (held+gas) cells (held+left) after qs := by
  induction trace with
  | done => exact .done _ _
  | debit cost _ ih => exact .debit (by omega) ih
  | @write gas _ value warm _ _ _ c _ enough paid _ ih =>
    rw [show held + (gas-(c.quote value warm).cost) = held+gas-(c.quote value warm).cost by omega] at ih
    exact .write (by omega) (by omega) ih

theorem combine {more : List StoreCharge} {final : List Cell} {last : Nat}
    (first : Stores gas cells left after qs) (second : Stores left after last final more) :
    Stores gas cells last final (qs ++ more) := by
  induction first with
  | done => exact second
  | debit cost _ ih => exact .debit cost (ih second)
  | write enough paid _ ih => exact .write enough paid (ih second)

-- Only committed writes enter the enclosing frame's storage trace.
-- The child's actual budget can be smaller than the enclosing budget.
theorem settleStores (paid : Funded s) (trace : Stores (grant s) cells x.left after qs)
    (result : parentResult s mem (.entered q) x = some out) :
    Stores s.gas cells out.gas (if x.result = .success then after else cells)
      (if x.result = .success then qs else []) := by
  have bound : Bounded s (.entered q) x := fun _ _ => frameBound (storeFrame q.depth trace)
  by_cases done : x.result = .success
  · have amount := (parentGas paid bound (r := childResult x) rfl mem).1
    have resume : out = finish s.kind s.args (debit s) mem (childResult x) :=
      (Option.some.inj result).symm
    rw [if_pos done,if_pos done,resume,amount,successful x done]
    have netGas := (netCost paid).1
    exact Stores.debit (by omega) (addRetained (debit s).gas trace)
  · have less := (resumeGas paid bound result).1
    rw [if_neg done,if_neg done]
    exact .debit (by omega) (.done _ _)

-- Restrict the journal to its refund counter. Preserve the separate Go
-- SubRefund and AddRefund appends and any intermediate uint64 values.
def counterEdit (delta value : Nat) : Work :=
  if delta = 0 then .skip else .edit (.refund value)

def chargeEdits (n : Nat) (q : StoreCharge) : Work :=
  let debited := n - q.remove
  let added := VMMemory.low (debited + q.add)
  .pair (counterEdit q.remove debited)
    (.pair (counterEdit q.add added) (counterEdit q.restore (VMMemory.low (added+q.restore))))

def counterWork (n : Nat) : List StoreCharge → Work
  | [] => .skip
  | q :: more => .pair (chargeEdits n q) (counterWork ((q.update n).getD 0) more)

def ReferenceCounter (r : Reference) := r.current.ledger.view.refund

theorem counterChange (r : Reference) (delta value : Nat)
    (unused : delta = 0 → value = ReferenceCounter r) :
    ReferenceCounter (copyRun r (counterEdit delta value)) = value := by
  by_cases zero : delta = 0
  · rw [counterEdit,if_pos zero]
    exact (unused zero).symm
  · rw [counterEdit,if_neg zero]
    rfl

theorem chargeMatches (r : Reference) (q : StoreCharge)
    (width : ReferenceCounter r < VMMemory.modulus) :
    ReferenceCounter (copyRun r (chargeEdits (ReferenceCounter r) q)) =
      VMMemory.low (VMMemory.low (ReferenceCounter r - q.remove + q.add) + q.restore) := by
  let n := ReferenceCounter r
  let debited := n - q.remove
  let added := VMMemory.low (debited + q.add)
  let first := copyRun r (counterEdit q.remove debited)
  let second := copyRun first (counterEdit q.add added)
  have one : ReferenceCounter first = debited :=
    counterChange r _ _ (by intro zero; simp [debited,n,zero])
  have two : ReferenceCounter second = added := by
    apply counterChange
    intro zero
    rw [one]
    simp [added,zero,VMMemory.lowSmall (show debited < VMMemory.modulus by unfold debited n; omega)]
  exact counterChange second q.restore (VMMemory.low (added+q.restore)) (by
    intro zero
    rw [two]
    simp [zero,VMMemory.lowSmall (show added < VMMemory.modulus from VMMemory.lowBound _)])

theorem countersMatch (r : Reference) (final : Nat)
    (width : ReferenceCounter r < VMMemory.modulus)
    (done : applyCharges (ReferenceCounter r) qs = some final) :
    ReferenceCounter (copyRun r (counterWork (ReferenceCounter r) qs)) = final := by
  induction qs generalizing r with
  | nil => exact Option.some.inj done
  | cons q qs ih =>
    simp only [applyCharges] at done
    obtain ⟨next,step,tail⟩ := Option.bind_eq_some_iff.mp done
    have same : ReferenceCounter (copyRun r (chargeEdits (ReferenceCounter r) q)) = next := by
      rw [chargeMatches r q width]
      unfold StoreCharge.update at step
      split at step
      · contradiction
      exact Option.some.inj step
    simp only [counterWork,copyRun,step,Option.getD_some]
    rw [← same]
    apply ih
    · rw [chargeMatches r q width]
      exact VMMemory.lowBound _
    · rw [same]; exact tail


-- A slot charge may update its access entry and refund counter even if
-- the subsequent debit is short or the frame is read-only. The rollback
-- of the failed frame restores both. No persistent storage edit occurs.
def failedWrite (gas : Nat) (readOnly : Bool) (c : Cell) (value : Nat) (warm : Bool) : Bool :=
  decide (gas < (c.quote value warm).cost) || readOnly

def tentative (n address slot : Nat) (q : StoreCharge) : Work :=
  .pair (.edit (.slot address slot)) (chargeEdits n q)

def storeWork (gas : Nat) (readOnly : Bool) (c : Cell) (value n address slot : Nat) (warm : Bool) : Work :=
  if gas ≤ sentry then .skip else
    let prices := tentative n address slot (c.quote value warm)
    if failedWrite gas readOnly c value warm then prices else
      .pair prices (.edit (.storage address slot value))

theorem attemptedStore {r : Reference} {pre post : List Cell} {c : Cell}
    (ok : Valid r) (bounded : CounterInvariant budget gas (ReferenceCounter r) (pre ++ c :: post))
    (value address slot : Nat) (ro : Bool)
    (started : sentry < gas)
    (stopped : gas < (c.quote value (r.current.ledger.view.slots (address,slot))).cost ∨ ro) :
    let warm := r.current.ledger.view.slots (address,slot)
    let price := c.quote value warm
    let body := storeWork gas ro c value (ReferenceCounter r) address slot warm
    checkStore gas c.original c.current value warm = some price ∧
    ∃ before after,
      execute (project (save r)) body = some before ∧
      price.update (ReferenceCounter r) = some before.journal.ledger.view.refund ∧
      before.journal.ledger.view.refund < VMMemory.modulus ∧
      revert before r.next = some after ∧
      after.journal = r.current ∧ after.validRevisions = (project r).validRevisions := by
  let warm := r.current.ledger.view.slots (address,slot)
  let price := c.quote value warm
  let body := tentative (ReferenceCounter r) address slot price
  have attempt := nestedScopes (save r) (validSave _ ok) body
  have quote := quotedCounter bounded value warm
  let first := copyRun (save r) (.edit (.slot address slot))
  have unchanged : ReferenceCounter first = ReferenceCounter r := by
    by_cases present : r.current.ledger.view.slots (address,slot) = true <;>
      simp [ReferenceCounter,first,copyRun,save,applyEdit,change,present,record]
  have size : ReferenceCounter first < VMMemory.modulus := by rw [unchanged]; exact counterRoom bounded
  have made := chargeMatches first price size
  rw [unchanged] at made
  have updated : price.update (ReferenceCounter r) = some (ReferenceCounter (copyRun (save r) body)) := by
    change price.update (ReferenceCounter r) = some (ReferenceCounter (copyRun first (chargeEdits (ReferenceCounter r) price)))
    rw [made,StoreCharge.update,if_neg (Nat.not_lt_of_ge quote.1)]
  have room : ReferenceCounter (copyRun (save r) body) < VMMemory.modulus := by
    rw [show ReferenceCounter (copyRun (save r) body) = _ from Option.some.inj (updated.symm.trans quote.2.2)]
    have fit := quote.2.1
    omega
  obtain ⟨after,revertAll,same,old,_⟩ := restoreParent r ok body
  simp only [execute,snapshotProject,attempt.run,Option.bind_some,↓reduceIte] at revertAll
  have failure : failedWrite gas ro c value (r.current.ledger.view.slots (address,slot)) := by
    simpa [failedWrite] using stopped
  simp only [storeWork,if_neg (Nat.not_le_of_gt started),if_pos failure]
  refine ⟨?_,_,after,attempt.run,updated,room,revertAll,same,old⟩
  rw [checkStore,if_neg (Nat.not_le_of_gt started)]
  rfl

theorem childCounter {s : Site} (paid : Funded s)
    (bounded : CounterInvariant budget s.gas counter cells) :
    CounterInvariant (budget - (debit s).gas - net s) (grant s) counter cells := by
  obtain ⟨width,clears,previous⟩ := bounded
  have total := (netCost paid).1
  exact ⟨by omega,clears,by omega⟩

theorem warmedCounter (r : Reference) (a : VMMemory.Args) :
    ReferenceCounter (warm r a) = ReferenceCounter r := by
  have counter := congrArg View.refund (warmView r a)
  exact counter

-- For a nested call, derive the exact returned gas and database
-- counter together. The counter-only journal deliberately omits all
-- other edits. The full-journal rollback theorem handles those edits.
theorem settledRefund {r : Reference} {p : Parent} {t : Target} (ok : Valid r)
    (paid : Funded s) (entered : dispatch s.kind p t s.args = .entered q)
    (bounded : CounterInvariant budget s.gas (ReferenceCounter r) cells)
    (trace : Stores (grant s) cells x.left after qs)
    (result : parentResult s mem (dispatch s.kind p t s.args) x = some out) :
    ∃ final last,
      applyCharges (ReferenceCounter r) qs = some final ∧
      execute (project r) (effects s.args (dispatch s.kind p t s.args) x .skip
        (counterWork (ReferenceCounter r) qs)) = some last ∧
      last.journal.ledger.view.refund = (if x.result = .success then final else ReferenceCounter r) ∧
      CounterInvariant budget out.gas last.journal.ledger.view.refund
        (if x.result = .success then after else cells) ∧
      out.gas + (grant s - (childResult x).credit) + net s = s.gas := by
  rw [entered] at result ⊢
  obtain ⟨final,charges,_,_⟩ := storeTrace trace (childCounter paid bounded)
  have combined := settleStores paid trace result
  obtain ⟨kept,updates,ready,_⟩ := storeTrace combined bounded
  let code := counterWork (ReferenceCounter r) qs
  let work := effects s.args (.entered q) x .skip code
  have checked := nestedScopes r ok work
  have measured : ReferenceCounter (copyRun r work) = (if x.result = .success then final else ReferenceCounter r) := by
    by_cases done : x.result = .success
    · rw [if_pos done]
      let entry := save (warm r s.args)
      have start : ReferenceCounter entry = ReferenceCounter r := warmedCounter _ _
      have width : ReferenceCounter entry < VMMemory.modulus := start ▸ counterRoom bounded
      have before := countersMatch (qs := qs) entry final width (by rw [start]; exact charges)
      rw [start] at before
      simp only [work,effects,rollback,snapshots,done,ne_eq,not_true_eq_false,decide_false,↓reduceIte]
      exact before
    · rw [if_neg done]
      simp only [work,effects,rollback,snapshots,decide_eq_true done,↓reduceIte]
      exact warmedCounter _ _
  have same : ReferenceCounter (copyRun r work) = kept := by
    rw [measured]
    by_cases done : x.result = .success
    · rw [if_pos done] at updates ⊢
      exact Option.some.inj (charges.symm.trans updates)
    · rw [if_neg done] at updates ⊢
      exact Option.some.inj updates
  refine ⟨final,_,charges,checked.run,measured,?_,?_⟩
  · rw [← same] at ready
    exact ready
  · have returned : out = finish s.kind s.args (debit s) mem (childResult x) :=
      (Option.some.inj result).symm
    rw [returned]
    exact (nestedGas paid (storeFrame q.depth trace) mem).1

end Ghost.VMCalls

#print axioms Ghost.VMCalls.storeFrame
#print axioms Ghost.VMCalls.addRetained
#print axioms Ghost.VMCalls.combine
#print axioms Ghost.VMCalls.settleStores
#print axioms Ghost.VMCalls.counterChange
#print axioms Ghost.VMCalls.chargeMatches
#print axioms Ghost.VMCalls.countersMatch
#print axioms Ghost.VMCalls.attemptedStore
#print axioms Ghost.VMCalls.childCounter
#print axioms Ghost.VMCalls.warmedCounter
#print axioms Ghost.VMCalls.settledRefund
