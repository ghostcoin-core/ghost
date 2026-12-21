import ClaimPolicy
import Change

namespace Ghost.Claim
open Ghost.Opening

-- A trusted association from decoded witness bodies to complete user key
-- identifiers and coin numbers. No key derivation or decryption is assumed
-- to be injective outside the associations supplied for this use.
structure Assignment where
  key : Input → Nat
  number : Input → Nat

def Assignment.read (d : Assignment) (a : Input) : Coin :=
  ⟨d.key a, d.number a, a.value⟩

structure Linked (d : Assignment) (K : Opening.Hash) (u : Use)
    (q : Quote) (r : Request) (t : Target) : Prop where
  rows : OutputRows K u
  decision : plan (d.read u.input) q r = some t
  fields : u.packet.recipient = t.recipient ∧ u.packet.out = t.out ∧ u.packet.fee = q.fee
  assigned : d.key u.successor = t.change.key ∧ d.number u.successor = t.change.number

variable {d : Assignment} {K : Opening.Hash} {u : Use}
  {q : Quote} {r : Request} {t : Target}

theorem packetBudget (h : Linked d K u q r t) :
    u.packet.fee ≤ q.limit ∧ u.packet.fee < u.input.value ∧
      u.change = t.change.value := by
  obtain ⟨limit, cost⟩ := approved h.decision
  have current := coinStep h.rows
  have planValue := conserved h.decision
  rw [h.fields.2.1, h.fields.2.2] at current
  rw [h.fields.2.2]
  change u.input.value = t.out + t.change.value + q.fee at planValue
  exact ⟨limit, cost, by omega⟩

theorem predictedChange (h : Linked d K u q r t) :
    d.read u.successor = t.change := by
  have value := (actualChange h.rows).2.symm.trans (packetBudget h).2.2
  unfold Assignment.read
  rw [h.assigned.1, h.assigned.2, value]

theorem protectedClaim {k saved} (h : Linked d K u q (.claim k saved) t) :
    k ≠ d.key u.input ∧ saved = some k ∧
    u.packet.out = 0 ∧ u.packet.recipient = 0 ∧
    d.read u.successor = ⟨k, 0, u.input.value - u.packet.fee⟩ ∧
    0 < u.successor.value := by
  obtain ⟨_, distinct, same, detail⟩ := claimPlan.mp h.decision
  have next := predictedChange h
  rw [detail] at next
  refine ⟨distinct, same, ?_, ?_, ?_, ?_⟩
  · rw [h.fields.2.1, detail]
  · rw [h.fields.1, detail]
  · rw [h.fields.2.2]; exact next
  · have lt := (packetBudget h).2.1
    have value : u.successor.value = u.input.value - q.fee := congrArg Coin.value next
    rw [value, ← h.fields.2.2]
    exact Nat.sub_pos_of_lt lt

theorem authenticatedNext {v place tree path} (h : Linked d K u q r t)
    (f : Follow K u v place tree path) :
    d.read v.input = t.change ∧
    v.input.commitment K = (record u place).leaf ∧ v.input.value = t.change.value := by
  have consumed := consumesChange f
  have same := consumed.2.2.2.1
  exact ⟨by rw [same]; exact predictedChange h, consumed.2.2.1,
    consumed.2.2.2.2.trans (packetBudget h).2.2⟩

theorem afterClaim {v place tree path paid fees rest k saved}
    (h : Linked d K u q (.claim k saved) t) (f : Follow K u v place tree path)
    (tail : Chain K v paid fees rest) :
    d.key v.input = k ∧ d.number v.input = 0 ∧
    u.input.value = q.fee + paid + fees + rest := by
  have same := (authenticatedNext h f).1
  rw [(claimPlan.mp h.decision).2.2.2] at same
  have total := changeBudget (Chain.more f tail)
  rw [(protectedClaim h).2.2.1, h.fields.2.2] at total
  exact ⟨congrArg Coin.key same, congrArg Coin.number same, by omega⟩

theorem paidNoReuse {s es v k saved} (h : Linked d K u q (.claim k saved) t)
    (sound : Sound K es) (stable : Stable (u.input.slot K) s es)
    (retained : u ∈ (replay s es).2) (other : v ∈ (replay s es).2)
    (paid : 0 < v.packet.out)
    (binding : OpeningBinding K v.input u.input) : ¬ Matches K v.input u.input := by
  intro same
  have input := sameOpening (canonicalInput (verifiedWin sound other))
    (canonicalInput (verifiedWin sound retained)) same.1 same.2.1 binding same.2.2
  have eq := uniqueWin sound stable retained other input.symm
  rw [← eq, (protectedClaim h).2.2.1] at paid
  exact Nat.lt_irrefl 0 paid

theorem exactlyOnce {s es} (h : Linked d K u q r t)
    (sound : Sound K es) (stable : Stable (u.input.slot K) s es)
    (win : u ∈ (replay s es).2)
    (binds : ∀ v ∈ (replay s es).2, Matches K v.input u.input → OpeningBinding K v.input u.input) :
    Spend.used s (u.input.slot K) = 0 ∧
    chargedTo K u.input (replay s es).2 = [u] ∧
    u.win.slot = u.input.slot K ∧ u.change = t.change.value := by
  have canon := canonicalInput (verifiedWin sound win)
  rw [fundedUses canon sound binds]
  have bound := onePerOpening u.input sound stable
  have member := memUses.mpr (And.intro win (rfl : u.input = u.input))
  refine ⟨?_, ?_, charged (verifiedWin sound win), (packetBudget h).2.2⟩
  · have len := List.length_pos_of_mem member
    omega
  · cases a : uses u.input (replay s es).2 with
    | nil => rw [a] at member; contradiction
    | cons x xs =>
      rw [a] at bound member
      cases xs with
      | nil => rw [List.mem_singleton.mp member]
      | cons => simp only [List.length_cons] at bound; omega

end Ghost.Claim

#print axioms Ghost.Claim.packetBudget
#print axioms Ghost.Claim.predictedChange
#print axioms Ghost.Claim.protectedClaim
#print axioms Ghost.Claim.authenticatedNext
#print axioms Ghost.Claim.afterClaim
#print axioms Ghost.Claim.paidNoReuse
#print axioms Ghost.Claim.exactlyOnce
