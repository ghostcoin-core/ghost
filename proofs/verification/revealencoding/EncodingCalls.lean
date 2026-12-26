import EncodingChecks

namespace Ghost.RevealEncoding

theorem coinInput (x : Coin) (n : Nat) :
    first ((x.checks n).take 3) = none ↔ x.Matched := by
  simp only [Coin.checks,List.take_succ_cons,List.take_zero,passed,coinRecovery,stopPass]
  simp [Coin.Matched,first,and_assoc]

theorem coinBeforePrice (x : Coin) (n : Nat) :
    first ((x.checks n).take 4) = none ↔ x.Matched ∧ x.Reusable := by
  simp only [Coin.checks,List.take_succ_cons,List.take_zero,passed,coinRecovery,rootReuse,stopPass]
  simp [Coin.Matched,first,and_assoc]

theorem dataInput (x : Data) (n : Nat) :
    first ((x.checks n).take 3) = none ↔ x.Matched := by
  simp only [Data.checks,List.take_succ_cons,List.take_zero,passed,dataRecovery,stopPass]
  simp [Data.Matched,first,and_assoc]

theorem whenCalled (query call : Call) (b : Bool) :
    query ∈ (if b then [call] else []) ↔ b = true ∧ query = call := by
  cases b <;> simp

theorem ancestorIff (x : Coin) (n height : Nat) :
    .ancestor height ∈ x.calls n ↔
      x.Matched ∧ x.status.root ≠ x.root ∧ x.height + 2 ≤ x.now.height ∧ height = x.height := by
  simp only [Coin.calls,List.mem_append,whenCalled]
  simp [coinInput,depthIff,and_assoc]

theorem coinQuoteIff (x : Coin) (n : Nat) (kind : Class) (amount : Bytes) :
    .price kind amount ∈ x.calls n ↔
      x.Matched ∧ x.Reusable ∧ kind = .coin ∧ amount = x.approved.val := by
  simp only [Coin.calls,List.mem_append,whenCalled]
  simp [coinBeforePrice,and_assoc]

theorem dataQuoteIff (x : Data) (n : Nat) (kind : Class) (amount : Bytes) :
    .price kind amount ∈ x.calls n ↔ x.Matched ∧ kind = .data ∧ amount = x.fee.drop 16 := by
  simp only [Data.calls,List.mem_append,whenCalled]
  simp [dataInput]

theorem coinTrackIff (x : Coin) (n : Nat) :
    .track ∈ x.calls n ↔ x.Authorized n := by
  simp only [Coin.calls,List.mem_append,whenCalled]
  simp [coinChecks]

theorem dataTrackIff (x : Data) (n : Nat) :
    .track ∈ x.calls n ↔ x.Authorized n := by
  simp only [Data.calls,List.mem_append,whenCalled]
  simp [dataChecks]

theorem noDataLookup (x : Data) (n height : Nat) : .ancestor height ∉ x.calls n := by
  simp only [Data.calls,List.mem_append,whenCalled]
  simp

#print axioms coinInput
#print axioms coinBeforePrice
#print axioms dataInput
#print axioms whenCalled
#print axioms ancestorIff
#print axioms coinQuoteIff
#print axioms dataQuoteIff
#print axioms coinTrackIff
#print axioms dataTrackIff
#print axioms noDataLookup

end Ghost.RevealEncoding
