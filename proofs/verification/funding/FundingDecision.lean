import FundingGas

namespace Ghost.Funding

def networkOK (i : Intent) (t : Terms) := t.chain = i.chain ∧ t.genesis ≠ zeroGenesis
def ready (i : Intent) (t : Terms) := networkOK i t ∧ t.nonce < max64 ∧ t.tip ≤ t.fee
def units (i : Intent) := gasLimit (payloadGas i.payload)
def total (i : Intent) (t : Terms) (e : Nat) := i.value + t.fee * units i e

def expected (i : Intent) (t : Terms) (e : Nat) :=
  retain i t (units i e) (total i t e)

/-- The first failing check. The two arithmetic failures and cap overrun share one error. -/
def failsFor (i : Intent) (t : Terms) (unitsFor : Nat → Nat) (why : Fault) : Prop :=
  match why with
  | .network => ¬ networkOK i t
  | .nonce => networkOK i t ∧ t.nonce = max64
  | .fee => networkOK i t ∧ t.nonce < max64 ∧ t.tip > t.fee
  | .scheme => ready i t ∧ surcharge t.scheme = none
  | .debit => ready i t ∧ ∃ e, surcharge t.scheme = some e ∧ t.limit < i.value + t.fee * unitsFor e
  | .envelope _ | .mismatch => False

def fails (i : Intent) (t : Terms) := failsFor i t (units i)

theorem planError {i : Intent} {t : Terms} (fits : t.fits) (unitsFor : Nat → Nat) (why : Fault) :
    plan i t unitsFor = .error why ↔ failsFor i t unitsFor why := by
  obtain ⟨_,_,_,_,nonce,_,_,limit⟩ := fits
  unfold plan
  split
  · rename_i h
    have bad : ¬networkOK i t := by simp [networkOK]; grind
    cases why <;> simp [failsFor, ready, bad]
  · rename_i h
    have net : networkOK i t := by simp [networkOK]; grind
    split
    · rename_i n
      cases why <;> simp [failsFor, ready, net, n]
    · rename_i n
      have lt : t.nonce < max64 := by omega
      split
      · rename_i fee
        cases why <;> simp [failsFor, ready, net, lt, n, fee, Nat.not_le.mpr fee]
      · rename_i fee
        have le : t.tip ≤ t.fee := by omega
        cases hs : surcharge t.scheme with
        | none => cases why <;> simp [failsFor, ready, net, lt, n, le, fee, hs]
        | some e =>
          simp only [checkedDebit _ _ _ limit]
          by_cases cap : i.value + t.fee * unitsFor e ≤ t.limit
          · cases why <;> simp [failsFor, ready, net, lt, n, le, fee, hs, cap, Nat.not_lt.mpr cap]
          · have above : t.limit < i.value + t.fee * unitsFor e := Nat.lt_of_not_ge cap
            cases why <;> simp [failsFor, ready, net, lt, n, le, fee, hs, cap, above]

theorem firstError {i : Intent} {t : Terms} (fits : t.fits) (why : Fault) :
    quote i t = .error why ↔ fails i t why :=
  planError fits (units i) why

theorem planAccepted {i : Intent} {t : Terms} (fits : t.fits) (unitsFor : Nat → Nat) (r : Request) :
    plan i t unitsFor = .ok r ↔ ready i t ∧
      ∃ e, surcharge t.scheme = some e ∧ i.value + t.fee * unitsFor e ≤ t.limit ∧
        retain i t (unitsFor e) (i.value + t.fee * unitsFor e) = r := by
  obtain ⟨_,_,_,_,nonce,_,_,limit⟩ := fits
  unfold plan
  split
  · rename_i h
    have bad : ¬networkOK i t := by simp [networkOK]; grind
    simp [ready,bad]
  · rename_i h
    have net : networkOK i t := by simp [networkOK]; grind
    split
    · rename_i n
      simp [ready,n]
    · rename_i n
      have lt : t.nonce < max64 := by omega
      split
      · rename_i fee
        simp [ready, Nat.not_le.mpr fee]
      · rename_i fee
        have le : t.tip ≤ t.fee := by omega
        cases hs : surcharge t.scheme with
        | none => simp
        | some e =>
          simp only [checkedDebit _ _ _ limit]
          by_cases cap : i.value + t.fee * unitsFor e ≤ t.limit <;>
            simp [ready,net,lt,le,cap]

theorem accepted {i : Intent} {t : Terms} (fits : t.fits) (r : Request) :
    quote i t = .ok r ↔ ready i t ∧
      ∃ e, surcharge t.scheme = some e ∧ total i t e ≤ t.limit ∧ expected i t e = r :=
  planAccepted fits (units i) r

theorem exactFields {i : Intent} {t : Terms} {r : Request} (fits : t.fits)
    (ok : quote i t = .ok r) :
    r.terms = t ∧ r.tx.chain = i.chain ∧ r.tx.chain = t.chain ∧ r.tx.nonce = t.nonce ∧
    r.tx.tip = t.tip ∧ r.tx.fee = t.fee ∧ r.tx.destination = some i.entry ∧
    r.tx.value = i.value ∧ r.tx.payload = i.payload ∧ r.tx.access = [] ∧
    r.debit = r.tx.value + r.tx.fee * r.tx.gas ∧ r.debit ≤ t.limit := by
  obtain ⟨⟨⟨chain,_⟩,_,_⟩,e,_,limit,rfl⟩ := (accepted fits r).mp ok
  exact ⟨rfl,rfl,chain.symm,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,limit⟩

theorem safeBounds {i : Intent} {t : Terms} {r : Request} (fits : t.fits)
    (width : i.payload.length = payloadWidth) (ok : quote i t = .ok r)
    (price used : Nat) (hp : price ≤ r.tx.fee) (hu : used ≤ r.tx.gas) :
    r.tx.nonce + 1 ≤ max64 ∧ r.tx.tip ≤ r.tx.fee ∧
    285528 ≤ r.tx.gas ∧ r.tx.gas ≤ 387368 ∧
    r.tx.value + price * used ≤ r.debit ∧ r.debit ≤ t.limit ∧ r.debit ≤ max128 := by
  obtain ⟨⟨_,n,tip⟩,e,s,limit,rfl⟩ := (accepted fits r).mp ok
  obtain ⟨_,_,_,_,_,_,_,fitsLimit⟩ := fits
  have ⟨low,high⟩ := gasRange width s
  exact ⟨n,tip,low,high,Nat.add_le_add_left (Nat.mul_le_mul hp hu) _,limit,Nat.le_trans limit fitsLimit⟩

theorem uniqueIntent {i j : Intent} {t u : Terms} {r : Request}
    (ft : t.fits) (fu : u.fits) (first : quote i t = .ok r) (second : quote j u = .ok r) :
    i = j ∧ t = u := by
  obtain ⟨a,b,_,_,_,_,c,d,e,_⟩ := exactFields ft first
  obtain ⟨f,g,_,_,_,_,h,k,l,_⟩ := exactFields fu second
  have ch := b.symm.trans g
  have en := Option.some.inj (c.symm.trans h)
  have val := d.symm.trans k
  have data := e.symm.trans l
  exact ⟨by cases i; cases j; simp_all, a.symm.trans f⟩

theorem raiseLimit {i : Intent} {t : Terms} {r : Request} {cap : Nat}
    (fits : t.fits) (ok : quote i t = .ok r) (covers : r.debit ≤ cap) (bound : cap ≤ max128) :
    quote i {t with limit := cap} = .ok {r with terms := {t with limit := cap}} := by
  obtain ⟨pass,e,s,_,rfl⟩ := (accepted fits r).mp ok
  have newFits : Terms.fits {t with limit := cap} := by
    obtain ⟨a,b,c,d,f,g,h,_⟩ := fits
    exact ⟨a,b,c,d,f,g,h,bound⟩
  exact (accepted newFits _).mpr ⟨pass,e,s,covers,rfl⟩

/-- Invert the debit limit without silently saturating a too-small budget to zero. -/
theorem affordable (i : Intent) (t : Terms) (e : Nat) :
    total i t e ≤ t.limit ↔
      i.value ≤ t.limit ∧ t.fee ≤ (t.limit - i.value) / units i e := by
  have pos : 0 < units i e := by unfold units gasLimit; omega
  rw [Nat.le_div_iff_mul_le pos]
  unfold total
  omega

theorem lowerLimit {i : Intent} {t : Terms} {r : Request} {cap : Nat}
    (fits : t.fits) (ok : quote i t = .ok r) (short : cap < r.debit) :
    quote i {t with limit := cap} = .error .debit := by
  obtain ⟨pass,e,s,limit,rfl⟩ := (accepted fits r).mp ok
  have newFits : Terms.fits {t with limit := cap} := by
    obtain ⟨a,b,c,d,f,g,h,m⟩ := fits
    exact ⟨a,b,c,d,f,g,h,Nat.le_trans (Nat.le_of_lt short) (Nat.le_trans limit m)⟩
  exact (firstError newFits _).mpr ⟨pass,e,s,short⟩

#print axioms affordable
#print axioms lowerLimit
#print axioms planError
#print axioms planAccepted
#print axioms firstError
#print axioms accepted
#print axioms exactFields
#print axioms safeBounds
#print axioms uniqueIntent
#print axioms raiseLimit

end Ghost.Funding
