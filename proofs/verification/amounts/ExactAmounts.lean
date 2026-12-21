import AllEquations

namespace Ghost.Amounts

def Records (p : Word) (t : Trace) (input : Nat) (x : Parts) : Prop :=
  amount (hidden t 120) = input ∧ amount (published p 163) = x.pay ∧
  amount (hidden t 984) = x.rest ∧ amount (published p 195) = x.fee

theorem readEquals {u v : Word} (same : ∀ i < 32, u i = v i) : amount u = amount v := by
  suffices h : ∀ n ≤ 32, readBE u n = readBE v n from h 32 (by decide)
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih => rw [readBE,readBE,same n (by omega),ih (by omega)]

theorem reports {x : Parts} (a : x.sum < 2^96) : Records (pub x) (grid x) x.sum x := by
  have b : x.pay < 2^96 ∧ x.rest < 2^96 ∧ x.fee < 2^96 := by unfold Parts.sum at a; omega
  refine ⟨?_,?_,?_,?_⟩
  · exact (readEquals (selectedByte x 120 x.sum (.inl ⟨rfl,rfl⟩))).trans (exactWord a)
  · exact (readEquals (fun _ => extractPay x)).trans (exactWord b.1)
  · exact (readEquals (selectedByte x 984 x.rest (.inr ⟨rfl,rfl⟩))).trans (exactWord b.2.1)
  · exact (readEquals (fun _ => extractFee x)).trans (exactWord b.2.2)

def Possible (input : Nat) (x : Parts) :=
  ∃ p t, Satisfies p t ∧ Records p t input x

theorem exactRange (input : Nat) (x : Parts) :
    Possible input x ↔ input < 2^96 ∧ input = x.pay + x.rest + x.fee := by
  constructor
  · rintro ⟨p,t,h,a,b,c,d⟩
    obtain ⟨u,_,_,_,eq⟩ := conservation h
    rw [a,b,c,d] at eq
    exact ⟨a ▸ u,eq⟩
  · rintro ⟨width,equal⟩
    have fits : x.sum < 2^96 := by rwa [equal] at width
    rw [equal]
    exact ⟨pub x,grid x,constructed x fits,reports fits⟩

theorem uniqueInput {a b : Nat} {x : Parts} (h : Possible a x) (g : Possible b x) : a = b :=
  ((exactRange a x).mp h).2.trans ((exactRange b x).mp g).2.symm

theorem exactRest (input pay fee : Nat) :
    (∃ change, Possible input ⟨pay,change,fee⟩) ↔ input < 2^96 ∧ pay + fee ≤ input := by
  simp only [exactRange]
  constructor
  · rintro ⟨change,w,e⟩
    omega
  · rintro ⟨w,e⟩
    exact ⟨input-(pay+fee),w,by omega⟩

theorem uniqueRest {input pay fee a b : Nat}
    (h : Possible input ⟨pay,a,fee⟩) (g : Possible input ⟨pay,b,fee⟩) : a = b := by
  rw [exactRange] at h g
  simp only at h g
  omega

theorem increased {input : Nat} {x : Parts} (h : Possible input x) {d : Nat} (pos : 0 < d) :
    ¬Possible input {x with pay := x.pay + d} ∧
    ¬Possible input {x with rest := x.rest + d} ∧
    ¬Possible input {x with fee := x.fee + d} := by
  simp only [exactRange] at h ⊢
  omega

theorem noExtraLimb (x : Parts) (overflow : 2^96 ≤ x.sum) (input : Nat) :
    ¬Possible input x := by
  rw [exactRange]
  unfold Parts.sum at overflow
  omega

theorem nonzero (x : Parts) (enough : x.sum < 2^96)
    (pay : 0 < x.pay) (rest : 0 < x.rest) (fee : 0 < x.fee) :
    ∃ p t, Satisfies p t ∧ amount (hidden t 120) = x.sum ∧
      0 < amount (published p 163) ∧ 0 < amount (hidden t 984) ∧ 0 < amount (published p 195) := by
  obtain ⟨a,b,c,d⟩ := reports enough
  exact ⟨pub x,grid x,constructed x enough,a,b.symm ▸ pay,c.symm ▸ rest,d.symm ▸ fee⟩

end Ghost.Amounts

#print axioms Ghost.Amounts.readEquals
#print axioms Ghost.Amounts.reports
#print axioms Ghost.Amounts.exactRange
#print axioms Ghost.Amounts.uniqueInput
#print axioms Ghost.Amounts.exactRest
#print axioms Ghost.Amounts.uniqueRest
#print axioms Ghost.Amounts.increased
#print axioms Ghost.Amounts.noExtraLimb
#print axioms Ghost.Amounts.nonzero
