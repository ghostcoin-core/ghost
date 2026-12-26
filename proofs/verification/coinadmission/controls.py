"""Positive baseline claims paired with changed public Rust fragments."""

EXAMPLES = """
open Ghost.CoinAdmission
def record : Snapshot :=
  let tip : Ghost.RevealEncoding.Tip := ⟨3,[9]⟩
  ⟨⟨tip,100,fun _ => none,fun _ _ => .error .cover⟩,tip,7,⟨2,50,1,2,11,15,90⟩,
    .settled ⟨98,21⟩,some 0,[],some (11,15),.ok 5⟩
def terms : Terms := ⟨7,5,77,some 2⟩
def reply : Reply :=
  ⟨true,[],[],List.replicate 16 1,List.replicate 32 2⟩
def empty : Snapshot := {record with coin := {record.coin with amount := 5}}
def noMarker : Snapshot :=
  {record with coin := {record.coin with marker := 0},opening := some (11,0)}
"""

ACCEPT = "(run (approval record terms)).error = none"
FEE = """if fee > max_fee {
            return Err(CoinSpendError::FeeLimit);
        }"""
NET = """if fee >= coin.amount {
            return Err(CoinSpendError::Amount);
        }"""
FEE_RULE = "⟨none,failIf (s.fee > t.limit) .feeLimit⟩"
NET_RULE = "⟨none,failIf (s.fee ≥ s.coin.amount) .amount⟩"
MARKER = """if coin.marker.as_bytes() == &[0; 32] {
            return Err(CoinSpendError::ReservedField);
        }"""
PRICE = "let fee = current.coin_reveal_fee()?;"
MARKER_RULE = "⟨none,failIf (s.coin.marker = 0) .reserved⟩"
PRICE_RULE = "⟨some .price,priceError s⟩"
ADDRESS = """if *recipient == [0; 20] {
                    return Err(CoinSpendError::Recipient);
                }"""
PART = """if let CoinSpend::Partial { amount, .. } = &action {
                    if !(1..available).contains(&amount.wei()) {
                        return Err(CoinSpendError::Amount);
                    }
                }"""
ADDRESS_RULE = "⟨none,failIf (t.recipient = 0) .recipient⟩"
PART_RULE = """⟨none,match t.partialAmount with
    | some n => failIf (¬ (1 ≤ n ∧ n < s.coin.amount - s.fee)) .amount
    | none => none⟩"""


def exchange(label, first, second, a, b, claim, spaces=8):
    sep = "\n" + " " * spaces
    return (label, first + sep + second, second + sep + first, a + ",\n  " + b, b + ",\n  " + a, claim)


CHANGES = (
    ("AmountWidth", "1 << 96", "1 << 97", "2^96 - 1", "2^97 - 1", "checkedAmount (2^96) = none"),
    ("Version", "[0x00, 0x02]", "[0x00, 0x03]", "[0,2]", "[0,3]", "(request record terms).version = [0,2]"),
    ("Chain", "chain_id.to_be_bytes()", "chain_id.to_le_bytes()", "pack 8 t.chain", "(pack 8 t.chain).reverse",
     "(request record terms).chain = [0,0,0,0,0,0,0,7]"),
    ("WrongOpening", "return Err(CoinSpendError::WrongKey)", "return Err(CoinSpendError::Rule)",
     ".wrongKey⟩", ".rule⟩", "(run (approval {record with opening := some (12,15)} terms)).error = some .wrongKey"),
    ("Marker", "coin.marker.as_bytes() ==", "coin.marker.as_bytes() !=", "s.coin.marker = 0",
     "s.coin.marker ≠ 0", ACCEPT),
    exchange("QuoteOrder", MARKER, PRICE, MARKER_RULE, PRICE_RULE,
             "(run (approval noMarker terms)).calls = [.opening]"),
    ("Ceiling", "fee > max_fee", "fee >= max_fee", "s.fee > t.limit", "s.fee ≥ t.limit", ACCEPT),
    ("Funds", "fee >= coin.amount", "fee > coin.amount", "s.fee ≥ s.coin.amount", "s.fee > s.coin.amount",
     "(run (approval empty {terms with partialAmount := none})).error = some .amount"),
    exchange("FeeOrder", FEE, NET, FEE_RULE, NET_RULE,
             "(run (approval empty {terms with limit := 4})).error = some .feeLimit"),
    ("Recipient", "*recipient == [0; 20]", "*recipient != [0; 20]",
     "t.recipient = 0", "t.recipient ≠ 0", ACCEPT),
    ("Lower", "1..available", "2..available", "1 ≤ n", "2 ≤ n",
     "(run (approval record {terms with partialAmount := some 1})).error = none"),
    ("Upper", "1..available", "1..=available", "n < s.coin.amount", "n ≤ s.coin.amount",
     "(run (approval record {terms with partialAmount := some 45})).error = some .amount"),
    exchange("PaymentOrder", ADDRESS, PART, ADDRESS_RULE, PART_RULE,
             "(run (approval record {terms with recipient := 0,partialAmount := some 0})).error = some .recipient", 16),
    ("Successor", "self.number.checked_add(1)", "self.number.checked_add(2)",
     "2^64 ≤ s.coin.number + 1", "2^64 ≤ s.coin.number + 2",
     "(run (approval {record with coin := {record.coin with number := 2^64-2}} terms)).error = none"),
    ("Tag", "remainder_tag == ZERO_TAG", "remainder_tag != ZERO_TAG",
     "r.tag = List.replicate", "r.tag ≠ List.replicate", "post reply = none"),
    ("Remainder", "remainder.marker.as_bytes() ==", "remainder.marker.as_bytes() !=",
     "r.nextMarker = List.replicate", "r.nextMarker ≠ List.replicate", "post reply = none"),
)

RESIDUAL = (
    ("Context", "chain_id != self.chain_id", "chain_id == self.chain_id"),
    ("Stamp", "current.checked_tip() != self.tip ||", "current.checked_tip() == self.tip ||"),
    ("Height", "h < self.height", "h <= self.height"),
    ("Reprice", "FeeClass::Coin.quote(self, Some(fee.wei()))?", "FeeClass::Coin.quote(self, None)?"),
    ("Payout", "out.extend_from_slice(&tx.out)", "out.extend_from_slice(&tx.fee)"),
    ("Location", "self.position != coin.position", "self.position == coin.position"),
    ("Refund", "out.extend_from_slice(&tx.remainder_tag)", "out.extend_from_slice(&tx.remainder_note)"),
    ("AmountBytes", "self.0.to_be_bytes()", "self.0.to_le_bytes()"),
)


def error(name, index, result, reason):
    return name, f"(expect {index}).approval.error = {result}", reason


def retry(name, index, result, reason):
    return name, f"((expect {index}).submitted.map Retry.error) = some {result}", reason


FALSE_CLAIMS = (
    error("Minimum", 2, "some .amount", "rejecting a partial payout with one wei of change"),
    error("NoChange", 6, "none", "paying the entire balance through a partial action"),
    error("NoPayout", 9, "none", "accepting a full zero payout"),
    error("NoBalance", 12, "some .amount", "pricing an empty record"),
    error("Stale", 34, "some (.chain .spent)", "checking spend status before the tip"),
    error("Spent", 35, "some .rule", "opening a spent record"),
    error("Unowned", 36, "some (.chain .feeCover)", "asking for a price after an opening mismatch"),
    error("LimitFirst", 37, "some .amount", "an insufficient balance overriding the fee ceiling"),
    error("InvalidPayee", 39, "some .amount", "checking a partial amount before the payee"),
    error("Serial", 40, "some .numbers", "number exhaustion before the partial amount check"),
    error("Path", 25, "none", "admitting an input with no path"),
    ("Refusal", "(expect 42).after = none", "turning a proof refusal into a built reveal"),
    ("ZeroTag", "(expect 43).after = none", "using the reserved change tag"),
    ("ZeroMarker", "(expect 44).after = none", "using the reserved change marker"),
    retry("Retained", 46, "(some .recordMismatch)", "rejecting a checked settled ancestor"),
    retry("Missing", 47, "none", "retaining a missing ancestor"),
    retry("Different", 48, "none", "retaining a different root at the original height"),
    retry("Age", 49, "none", "retaining a root with too little depth"),
    retry("Used", 50, "none", "reusing a spent replacement record"),
    retry("Moved", 56, "none", "moving a payment to a different position"),
    retry("Expired", 58, "none", "skipping the submission quote"),
    retry("Capacity", 60, "none", "placing an oversized proof in the packet"),
)
