import FrameLayout

namespace Ghost.Frame

inductive Intent where
  | legacy | payment | publish | withdraw | attest | escrow | call | statement
  deriving DecidableEq

def layout : Intent → Layout
  | .legacy => oldCoin
  | .payment => coin
  | .publish => release
  | .withdraw => revoke
  | .attest => hold
  | .escrow => policy
  | .call => action
  | .statement => preimage

def header (q : Intent) := (layout q).code
def frameTag (q : Intent) := (layout q).tag

def complete (q : Intent) : Prop :=
  (layout q).size = 42 + (header q).length + (layout q).widths.sum ∧
  (frameTag q).length = (frameTag q).headD 0 + 1 ∧
  (layout q).order.length = (layout q).widths.length ∧
  (layout q).order.Nodup ∧
  (∀ i ∈ (layout q).order, i < (layout q).widths.length) ∧
  (∀ w ∈ (layout q).widths, 0 < w)

theorem checkedLayouts (q : Intent) : complete q := by
  cases q <;> unfold complete <;> decide +kernel

theorem headerCodes (q : Intent) :
    ((header q).length = 3 ∨ (header q).length = 5) ∧
    (header q).length = ((layout q).size - (layout q).widths.sum) - 42 := by
  cases q <;> decide

theorem distinctCodes (a b : Intent) (h : (header a).length ≤ (header b).length)
    (eq : header a = (header b).take (header a).length) : a = b := by
  have check : (header a).length ≤ (header b).length →
      header a = (header b).take (header a).length → a = b := by
    cases a <;> cases b <;> decide
  exact check h eq

theorem sharedPrefix (a b : Intent) :
    frameTag a = frameTag b ↔ a = b ∨ (a = .publish ∧ b = .withdraw) ∨
      (a = .withdraw ∧ b = .publish) := by
  cases a <;> cases b <;> decide +kernel

theorem purposeCodes :
    (header .publish).take 4 = (header .withdraw).take 4 ∧
    (header .publish).drop 4 = [2] ∧ (header .withdraw).drop 4 = [3] ∧
    (header .attest).drop 4 = [4] ∧ header .legacy ≠ header .payment := by decide

end Ghost.Frame

#print axioms Ghost.Frame.checkedLayouts
#print axioms Ghost.Frame.headerCodes
#print axioms Ghost.Frame.distinctCodes
#print axioms Ghost.Frame.sharedPrefix
#print axioms Ghost.Frame.purposeCodes
