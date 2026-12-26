import MixedBranch

namespace Ghost.DataFlow.Sample

def enters (blocks : List Block) := (run keys (initial seed) blocks).isSome

def storeFirst (nonce id amount : Nat) : Item :=
  .store payer nonce id ⟨322744,100000000000,1000000000,r2.base,amount⟩ ⟨32068,0⟩

def fund (items : List Item) (limit : Nat := 30000000) :=
  enters [r1,{r2 with items,limit}]

def modified (f : Close → Close) (r : Block) : Block :=
  { r with items := r.items.map (fun a =>
      match a with
      | .close c => .close (f c)
      | _ => a) }

def release (f : Close → Close) :=
  enters [r1,r2,r3,modified f r4]

def replaceSecond (f : Close → Close) := enters (winning ++ [modified f r14])

def lastFile (f : Close → Close) :=
  enters (winning ++ [r14,r15,r16,r17,r18,r19,modified f r20])

def observations (f : Seen → Seen) : Option (List Seen) :=
  some (switchRead ++ [s14,s15,s16,s17,s18,s19,f s20])

def same (f : Seen → Seen) :=
  view keys payer [] (initial seed) selected == observations f

def depositA := storeFirst 0 1 Opening.nodeReserve
def depositB := storeFirst 1 2 Opening.nodeReserve
def finalBill := stub r20 0 (.close ⟨4,4,1,recipient,15067741376915806,462358827⟩)

example : fund [depositA,depositB] = true := by decide +kernel
example : fund [depositA,depositB] (290676 + 322744) = true := by decide +kernel
example : release id = true := by decide +kernel
example : replaceSecond id = true := by decide +kernel
example : lastFile id = true := by decide +kernel
example : same id = true := by decide +kernel
example : s20.bills = [finalBill] := by decide +kernel

-- Check the second reservation against the remaining pool, even after a refund.
example : ¬ (fund [depositA,depositB] (290676 + 322744 - 1) = true) := by decide +kernel
-- A successful prefix cannot commit the rest of a failed block.
example : ¬ (fund [depositA,depositA] = true) := by decide +kernel
-- Reordering two valid deposits changes nonce admission.
example : ¬ (fund [depositB,depositA] = true) := by decide +kernel
-- The deposit must cover one complete reserve.
example : ¬ (fund [storeFirst 0 1 (Opening.nodeReserve - 1)] = true) := by decide +kernel
-- There is no extra deposit credit.
example : ¬ (fund [storeFirst 0 1 (Opening.nodeReserve + 1)] = true) := by decide +kernel
-- Append labels must be fresh within the same inventory.
example : ¬ (fund [depositA,storeFirst 1 1 Opening.nodeReserve] = true) := by decide +kernel
-- The payer cannot skip the next nonce.
example : ¬ (fund [depositA,storeFirst 2 2 Opening.nodeReserve] = true) := by decide +kernel
-- An unknown purpose cannot close a file.
example : ¬ (release (fun c => {c with purpose := 3}) = true) := by decide +kernel
-- A successful observation does not justify a missing input.
example : ¬ (release (fun c => {c with label := 4}) = true) := by decide +kernel
-- The supplied window reference must belong to one of the two pages.
example : ¬ (release (fun c => {c with reference := c.reference + 1}) = true) := by decide +kernel
-- A different amount cannot reuse a prior price.
example : ¬ (release (fun c => {c with fee := c.fee - 1}) = true) := by decide +kernel
-- Charge the entire fixed gas cost.
example : ¬ (enters [r1,r2,r3,{r4 with limit := Opening.gasData - 1}] = true) := by decide +kernel
-- The block base comes from its own parent.
example : ¬ (enters [r1,r2,r3,{r4 with base := r4.base + 1}] = true) := by decide +kernel
-- A changed purpose and marker cannot consume the already released first input.
example : ¬ (replaceSecond (fun c => {c with label := 1, purpose := 2}) = true) := by decide +kernel
-- Retain the first marker even on a heavier suffix.
example : ¬ (replaceSecond (fun c => {c with marker := 1}) = true) := by decide +kernel
-- A newly supplied marker cannot undo a revocation.
example : ¬ (lastFile (fun c => {c with label := 2}) = true) := by decide +kernel
-- A new input cannot use the revoked marker.
example : ¬ (lastFile (fun c => {c with marker := 2}) = true) := by decide +kernel
-- One transfer cannot erase another transfer's receipt gas.
example : ¬ (s2.gas = 290664) := by decide +kernel
-- Coin and data deposits share one nonce stream.
example : ¬ (s2.nonce = 1) := by decide +kernel
-- A release does not roll back one append.
example : ¬ (s4.files = 2) := by decide +kernel
-- A data spend does not append a change note.
example : ¬ (s4.coins = 3) := by decide +kernel
-- Reversal removes the old spend from the selected marker index.
example : ¬ (s13.fileMarkers = [1,3]) := by decide +kernel
-- The replacement does not retain orphaned coin change.
example : ¬ (s13.coins = s8.coins) := by decide +kernel
-- Hidden stock after the reorganization differs from the displaced stock.
example : ¬ (s13.hidden = s8.hidden) := by decide +kernel
-- Observe a nonempty last reserve.
example : ¬ (s19.hidden = 0) := by decide +kernel
-- A remaining reserve cannot disappear as fee burn alone.
example : ¬ (s20.stock + logBurn chosenRead = Emission.issued .fast 16) := by decide +kernel
-- Check the full release amount in the public counters.
example : ¬ (same (fun s => {s with outgoing := s.outgoing - 1}) = true) := by decide +kernel
-- Check the public payer balance.
example : ¬ (same (fun s => {s with balances := s.balances.reverse}) = true) := by decide +kernel
-- Check the account nonce after every included message.
example : ¬ (same (fun s => {s with nonce := s.nonce + 1}) = true) := by decide +kernel
-- Do not sort stored markers by supplied coin label.
example : ¬ (same (fun s => {s with coinMarkers := [1,3,4]}) = true) := by decide +kernel
-- Do not sort stored markers by supplied file label.
example : ¬ (same (fun s => {s with fileMarkers := [1,2,3,4]}) = true) := by decide +kernel
-- The first coin spend appends after the two existing leaves.
example : ¬ (same (fun s => {s with coinPositions := [0,3,4]}) = true) := by decide +kernel
-- The billed tip and the burned fee are different.
example : ¬ (same (fun s => {s with bills := [{finalBill with paid := finalBill.burned}]}) = true) := by decide +kernel
-- No zero gas offset for a nonempty receipt.
example : ¬ (same (fun s => {s with bills := [{finalBill with cumulative := 0}]}) = true) := by decide +kernel
-- The release kind is visible even when no public payout is made.
example : ¬ (same (fun s => {s with bills := [{finalBill with purpose := 2}]}) = true) := by decide +kernel
-- The verifier address belongs to the event.
example : ¬ (same (fun s => {s with bills := [{finalBill with verifier := 0}]}) = true) := by decide +kernel

end Ghost.DataFlow.Sample
