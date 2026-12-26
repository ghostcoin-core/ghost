"""Changed expressions and independent false statements at fee boundaries."""

EXAMPLES = """
open Ghost.AdmissionFees
def atHeight (h : Nat) : Profile := ⟨h-1,fun _ => some ⟨8,4,0⟩⟩
def previousOffer : Profile := ⟨3,fun h => some ⟨8,4,if h = 0 then 0 else 1⟩⟩
"""

# Each control changes the translated term, the answers from the named
# native row, and the truth value of one baseline Lean proposition.
CHANGES = (
    ("Window", "WINDOW: u64 = 4", "WINDOW: u64 = 2", "width : Nat := 4", "width : Nat := 2",
     3, "first (atHeight 7) = 4"),
    ("Half", "limit / 2;", "limit / 3;", "p.limit / 2", "p.limit / 3",
     2, "targetOf ⟨10,3,4⟩ = 5"),
    ("Full", "used > limit", "used >= limit", "v.used > v.limit", "v.used ≥ v.limit",
     18, "prepare ⟨3,fun _ => some ⟨8,8,1⟩⟩ = none"),
    ("Denominator", "        / 8;", "        / 9;", "targetOf p / 8", "targetOf p / 9",
     19, "childOf ⟨8,0,72⟩ = 63"),
    ("Rise", "change.max(1)", "change.max(2)", "max (change p) 1", "max (change p) 2",
     17, "childOf ⟨10,6,0⟩ = 1"),
    ("Growth", "reference / 20_000", "reference / 20_001", "ref / 20000", "ref / 20001",
     32, "total .coin 20000 = 658774654543"),
    ("Tip", "div_ceil(10)", "div_ceil(11)", "(base + 9) / 10", "(base + 10) / 11",
     0, "total .coin 0 = 29276272"),
    ("Equality", "next_base > total", "next_base >= total", "beta > v", "beta ≥ v",
     7, "covered .coin 26614792 1 = .fee 26614792"),
    ("CoverError", "return Err(FeeError::Cover);", "return Err(FeeError::Range);",
     "then .failed .cover", "then .failed .range", 8, "covered .coin 1 1 = .failed .cover"),
    ("Current", "if paid != total {\n                let previous",
     "if paid == total {\n                let previous",
     "paid ≠ v then prior", "paid = v then prior", 1,
     "quote .coin (atHeight 1) (some 29276272) = .fee 29276272"),
    ("Previous", "if paid != total {\n                    return Err(FeeError::Window);",
     "if paid == total {\n                    return Err(FeeError::Window);",
     "paid ≠ v then .failed .window", "paid = v then .failed .window", 2,
     "quote .coin previousOffer (some 29276272) = .fee 29276272"),
    ("Reserve", "Self::Data => DATA_RESERVE_WEI,", "Self::Data => DATA_RESERVE_WEI - 1,",
     "=> 250000000000000000", "=> 249999999999999999", 31,
     "allowed .data 250000000000000000 = true"),
    ("DataGas", "Self::Data => DATA_REVEAL_GAS,", "Self::Data => DATA_REVEAL_GAS - 1,",
     "=> 26333252", "=> 26333251", 30, "gas .data = 26333252"),
)

# These are outside the expression lowering. The exact source check
# must catch them even if no projected equation changes.
RESIDUAL = (
    ("BaseSlot", "header.rs", "let base = field(15);", "let base = field(14);"),
    ("GasSlot", "header.rs", "integer(field(9))", "integer(field(8))"),
    ("Width", "header.rs", "let mut fee = [0; 16];", "let mut fee = [0; 15];"),
    ("Amount", "native.rs", "if wei > V_MAX", "if wei >= V_MAX"),
    ("Class", "native.rs", "FeeClass::Coin.quote(self, None)", "FeeClass::Data.quote(self, None)"),
    ("DataOffer", "native.rs", "self.data_fee(None)", "self.data_fee(Some(0))"),
    ("Request", "native.rs", "self.data_fee(Some(fee.wei()))", "self.data_fee(None)"),
    ("Mapping", "native.rs", "FeeError::Amount => Self::Fee,", "FeeError::Amount => Self::FeeRange,"),
)

FALSE_CLAIMS = (
    ("Roll", "first (atHeight 4) = 0", "using a past base at a boundary"),
    ("Below", "quote .coin (atHeight 1) (some 0) = .failed .window", "window before amount"),
    ("Matching", "quote .coin (atHeight 1) (some 1) = .fee 1", "an arbitrary paid value"),
    ("NoPrior", "prior .coin (atHeight 1) 29276272 = .fee 29276272", "a prior window at genesis"),
    ("FeeClass", "total .coin 0 = total .data 0", "interchanging reveal gas"),
    ("Above", "covered .data 250000000000000001 0 = .fee 250000000000000001", "excess reserve"),
    ("Missing", "quote .data ⟨6,fun _ => none⟩ none = .failed .range", "missing tip as overflow"),
    ("Height", "prepare ⟨2^64-1,fun _ => none⟩ = some .header", "a header before height overflow"),
    ("Limit", "prepare ⟨3,fun _ => some ⟨8,9,0⟩⟩ = none", "gas beyond the limit"),
    ("Replaced", "agrees (compact row1) row6 = true", "an unchanged price after replacement"),
    ("Coverage", "quote .coin (compact row8) (some row7.coin.paid) = row7.coin.checked", "unchanged cover one unit over the bound"),
    ("Short", "quote .data (compact row10) (some row9.data.paid) = row9.data.checked", "skipping an unavailable previous fee"),
    ("Recurs", "quote .coin (compact row5) (some row5.coin.paid) = .failed .window", "age alone invalidating a recurring price"),
    ("Rewind", "quote .data (compact row38) (some row38.data.paid) = .failed .window", "a lower tip always rejecting"),
    ("Expired", "quote .coin (compact row4) (some row4.coin.paid) = .fee row4.coin.paid", "using an expired price"),
    ("Wide", "quote .coin (compact row33) none = .failed .range", "a 17-byte base as arithmetic overflow"),
    ("Ignored", "quote .data (compact row36) (some row36.data.paid) = .failed .header", "reading an unnecessary prior header"),
    ("Prior", "quote .coin (compact row2) (some row2.coin.paid) = row2.coin.offer", "replacing a completed payment's fee"),
)


COIN_FALSE = (
    ("AcceptedRoot", "coinCase row9 row14 1 = coinCase row9 row14 2", "ignoring the old root lookup"),
    ("NoSpend", "coinCase row9 row4 3 = coinCase row9 row4 0", "payment pricing before spent status"),
    ("Cap", "coinCase row9 row14 5 = coinCase row9 row14 0", "ignoring the fee limit"),
    ("OldFee", "coinCase row9 row14 0 = .inr ((compact row14).current .coin,none)",
     "rewriting a completed payment at rollover"),
)

DATA_EXAMPLES = """
def offered : Ghost.RevealEncoding.Amount := ⟨[0,0,0,0,0,0,0,0,0,115,199,98,99,67,169,146],rfl⟩
"""
DATA_FALSE = (
    ("Root", "dataCase row9 row14 1 .reveal offered = dataCase row9 row14 0 .reveal offered",
     "a replacement data root with matching price"),
    ("NoOwner", "dataCase row9 row14 5 .revoke offered = dataCase row9 row14 0 .revoke offered",
     "revocation without ownership"),
    ("Priority", "dataCase row9 row4 3 .reveal offered = dataCase row9 row4 0 .reveal offered",
     "the new window masking spent data"),
    ("FeeCover", "dataCase row9 row40 0 .revoke offered = dataCase row9 row39 0 .revoke offered",
     "revocation after the next base exceeds cover"),
)
