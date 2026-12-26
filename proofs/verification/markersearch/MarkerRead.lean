import MarkerPath

namespace Ghost.MarkerSearch
open Ghost.Quota

-- Only old probes and newly appended cells are constrained. A cell that
-- becomes reachable for the first time may have any value, including a
-- read or decoding failure.
structure Updated (old now : Reader) (h : Hint) (seen : List Nat) : Prop where
  ordered : h.first ≤ h.after
  writes : ∀ i, written h i = true → observe (now i) = some true
  retained : ∀ i ∈ seen, written h i = false → observe (now i) = observe (old i)

def fresh (seen : List Nat) (h : Hint) (i : Nat) := !(decide (i ∈ seen)) && !written h i

def probe (r : Reader) (h : Hint) (lo hi i : Nat) : Option Bool :=
  if needsProbe h lo hi i then observe (r i) else some (predicted h i)

theorem skippedKnown (old now : Reader) (h : Hint) (seen : List Nat)
    (lo hi i : Nat) (commit : Updated old now h seen)
    (path : i ∈ seen ↔ previous h lo hi = true)
    (observed : previous h lo hi = true → observe (old i) = some (decide (i < h.first))) :
    needsProbe h lo hi i = fresh seen h i ∧ probe now h lo hi i = observe (now i) := by
  constructor
  · simp [needsProbe,fresh,path]
  · by_cases added : written h i = true
    · have result := commit.writes i added
      have below : i < h.after := (of_decide_eq_true added).2
      simp [probe,needsProbe,added,predicted,below,result]
    · have absent := Bool.eq_false_iff.mpr added
      by_cases shared : previous h lo hi = true
      · have unchanged := commit.retained i (path.mpr shared) absent
        have before : i < h.after ↔ i < h.first := by
          have bound := commit.ordered
          simp only [written,decide_eq_false_iff_not] at absent
          omega
        simp [probe,needsProbe,shared,predicted,before,unchanged,observed shared]
      · simp [probe,needsProbe,shared,absent]

-- Logical positions include all midpoint choices. Physical positions
-- include exactly the calls to h.read, in order, up to the first error.
structure Trace where
  logical : Answer
  physical : List Nat
  deriving DecidableEq

def original (a : Answer) : Trace := ⟨a,a.positions⟩

def filtered (seen : List Nat) (h : Hint) (a : Answer) : Trace :=
  ⟨a,a.positions.filter (fresh seen h)⟩

def prepend (i count : Nat) (actual : Bool) (rest : Trace) : Trace :=
  ⟨add i count rest.logical,if actual then i::rest.physical else rest.physical⟩

def walk (r : Reader) (h : Hint) : Nat → Nat → Nat → Trace
  | 0,lo,hi => if lo < hi then original stopped else original (returned lo)
  | fuel+1,lo,hi =>
    if lo < hi then
      let mid := pivot lo hi
      let paid := needsProbe h lo hi mid
      match probe r h lo hi mid with
      | none => prepend mid 0 paid (original stopped)
      | some false => prepend mid 0 paid (walk r h fuel lo mid)
      | some true => prepend mid 1 paid (walk r h fuel (mid+1) hi)
    else original (returned lo)

theorem filterCons (i count : Nat) (seen : List Nat) (h : Hint) (a : Answer) :
    prepend i count (fresh seen h i) (filtered seen h a) = filtered seen h (add i count a) := by
  simp [prepend,filtered,add,List.filter_cons]

theorem searchStep (r : Reader) (fuel lo hi : Nat) (live : lo < hi) (word : Typed r) :
    search r maxHeight (fuel+1) lo hi =
      let mid := middle lo hi
      match observe (r mid) with
      | none => add mid 0 stopped
      | some false => add mid 0 (search r maxHeight fuel lo mid)
      | some true => add mid 1 (search r maxHeight fuel (mid+1) hi) := by
  rw [search,if_pos live]
  dsimp only
  cases state : r (middle lo hi) with
  | missing | failed => rfl
  | stored n => simp [observe,word _ _ state]

theorem walkExact (old now : Reader) (h : Hint) (seen : List Nat) (fuel lo hi : Nat)
    (past : Typed old) (current : Typed now) (commit : Updated old now h seen)
    (path : Follows old h seen fuel lo hi) :
    walk now h fuel lo hi = filtered seen h (search now maxHeight fuel lo hi) := by
  induction fuel generalizing lo hi with
  | zero => by_cases branch : lo < hi <;> simp [walk,search,branch,filtered,original,returned,stopped]
  | succ fuel ih =>
    by_cases live : lo < hi
    · obtain ⟨member,earlier,left,right⟩ := pathStep old h seen fuel lo hi past live path
      obtain ⟨reads,decision⟩ := skippedKnown old now h seen lo hi _ commit member earlier
      rw [walk,if_pos live,searchStep now _ _ _ live current]
      simp only [samePivot,reads,decision]
      cases observe (now (middle lo hi)) with
      | none => exact filterCons _ _ _ _ stopped
      | some answer =>
        cases answer
        · rw [ih _ _ left]; exact filterCons _ _ _ _ _
        · rw [ih _ _ right]; exact filterCons _ _ _ _ _
    · simp [walk,search,live,filtered,original,returned]

def markerCount (index : Nat) (h : Hint) (r : Reader) (fuel cap : Nat) : Trace :=
  if bypass h index then original (search r maxHeight fuel 0 cap)
  else walk r h fuel 0 cap

def Valid (h : Hint) (r : Reader) (fuel cap : Nat) :=
  ∃ old, Typed old ∧ (search old maxHeight fuel 0 cap).count = some h.first ∧
    Updated old r h (search old maxHeight fuel 0 cap).positions

theorem noHint (index : Nat) (h : Hint) (r : Reader) (fuel cap : Nat)
    (unused : h.after = 0 ∨ h.index ≠ index ∨ index = maxHeight) :
    markerCount index h r fuel cap = original (search r maxHeight fuel 0 cap) := by
  simp [markerCount,bypass,unused]

theorem probeOrder (index : Nat) (h : Hint) (old now : Reader) (fuel cap : Nat)
    (use : bypass h index = false) (past : Typed old) (current : Typed now)
    (count : (search old maxHeight fuel 0 cap).count = some h.first)
    (commit : Updated old now h (search old maxHeight fuel 0 cap).positions) :
    markerCount index h now fuel cap =
      filtered (search old maxHeight fuel 0 cap).positions h (search now maxHeight fuel 0 cap) := by
  rw [markerCount,if_neg (by simp [use])]
  exact walkExact _ _ _ _ _ _ _ past current commit (initial old h fuel cap count)

theorem exactSearch (index : Nat) (h : Hint) (r : Reader) (fuel cap : Nat) (word : Typed r)
    (ok : bypass h index = false → Valid h r fuel cap) :
    (markerCount index h r fuel cap).logical = search r maxHeight fuel 0 cap ∧
    (markerCount index h r fuel cap).physical.Sublist (search r maxHeight fuel 0 cap).positions := by
  cases use : bypass h index with
  | true => simp [markerCount,use,original]
  | false =>
    obtain ⟨old,past,count,commit⟩ := ok use
    rw [probeOrder _ _ _ _ _ _ use past word count commit]
    exact ⟨rfl,List.filter_sublist⟩

#print axioms skippedKnown
#print axioms filterCons
#print axioms searchStep
#print axioms walkExact
#print axioms noHint
#print axioms probeOrder
#print axioms exactSearch

end Ghost.MarkerSearch
