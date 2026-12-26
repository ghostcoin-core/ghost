"""Edited public prefixes and false implications for the admission kernel checks."""

# Each statement is checked once on the unmodified translation, then
# rechecked on just its corresponding edited translation.
EXAMPLES = """
open Ghost.DataAdmission Ghost.RevealEncoding
def minimum : Amount := ⟨List.replicate 15 0 ++ [1],by simp⟩
def ask : Terms := ⟨.reveal,List.replicate 20 5,minimum⟩
def snap : Snapshot :=
  let id : Tip := ⟨7,List.replicate 32 3⟩
  ⟨⟨id,1,fun _ => none,fun _ _ => .ok minimum⟩,id,false,[1,2,3,4,5,6,7,8],
    List.replicate 32 4,List.replicate 32 5,List.replicate 32 6,List.replicate 32 7,true⟩
def challenge : Question :=
  ⟨true,parameters snap,snap.root,snap.fingerprint,snap.marker,some snap.marker⟩
"""

FEE = """if !(1..=DATA_RESERVE_WEI).contains(&terms.fee.wei()) {
            return Err(DataError::Fee);
        }"""
OWNER = """if !self.matches_key(key) {
            return Err(DataError::WrongKey);
        }"""
FEE_RULE = "⟨none,reject (!allowedFee (HeaderParse.integer t.fee.val)) .fee⟩"
OWNER_RULE = "⟨some .owner,reject (!s.owns) .wrongKey⟩"
PARAMS = "*params != current.data_params(self.chain_id())"
ROOT = "context.root != self.root()"
PARAMS_RULE = "⟨some .domain,reject (q.params != parameters s) .recordMismatch⟩"
ROOT_RULE = "⟨none,reject (q.root != s.root) .recordMismatch⟩"
COMPARISONS = ",\n  ".join([
    PARAMS_RULE, ROOT_RULE, "⟨none,reject (q.fingerprint != s.fingerprint) .recordMismatch⟩",
    "⟨some .witness,reject (q.observedRoot != some q.markerRoot) .recordMismatch⟩",
])
HOLD = "(run (hold snap challenge)).reason = none"

CHANGES = (
    ("FeeMinimum", "(1..=", "(2..=", "1 ≤ n", "2 ≤ n", "allowedFee 1 = true"),
    ("FeeLimit", "250_000_000_000_000_000", "249_999_999_999_999_999",
     "250000000000000000", "249999999999999999", "allowedFee 250000000000000000 = true"),
    ("FeeInclusive", "1..=DATA_RESERVE_WEI", "1..DATA_RESERVE_WEI",
     "n ≤ 250", "n < 250", "allowedFee 250000000000000000 = true"),
    ("Order", FEE + "\n        " + OWNER, OWNER + "\n        " + FEE,
     FEE_RULE + ",\n  " + OWNER_RULE, OWNER_RULE + ",\n  " + FEE_RULE,
     "(run (release snap {ask with fee := ⟨List.replicate 16 0,by simp⟩})).calls = []"),
    ("FeeReason", "return Err(DataError::Fee)", "return Err(DataError::WrongKey)",
     FEE_RULE, FEE_RULE.replace(".fee⟩", ".wrongKey⟩"),
     "(run (release snap {ask with fee := ⟨List.replicate 16 0,by simp⟩})).reason = some .fee"),
    ("ReleaseOwner", FEE + "\n        if !self.matches_key", FEE + "\n        if self.matches_key",
     OWNER_RULE + ",", OWNER_RULE.replace("!", "") + ",", "(run (release snap ask)).reason = none"),
    ("ChainBytes", "chain_id.to_be_bytes()", "chain_id.to_le_bytes()", "s.chainId,", "s.chainId.reverse,",
     "(parameters snap).chainId = snap.chainId"),
    ("Version", "[0x00, 0x01]", "[0x00, 0x02]", "[0,1]", "[0,2]", "(parameters snap).version = [0,1]"),
    ("Purpose", "purpose: terms.purpose", "purpose: DataPurpose::Revoke",
     "t.purpose", ".revoke", "(request snap ask).purpose = .reveal"),
    ("Party", "party = [0; 32]", "party = [7; 32]",
     "replicate 12 0", "replicate 12 7", "(request snap ask).party.take 12 = List.replicate 12 0"),
    ("Rule", "32] = [0; 32]", "32] = [1; 32]", "replicate 32 0", "replicate 32 1",
     "(request snap ask).rule = List.replicate 32 0"),
    ("HoldOwner", OWNER + "\n        Ok(())", OWNER.replace("!", "") + "\n        Ok(())",
     OWNER_RULE + "]", OWNER_RULE.replace("!", "") + "]", HOLD),
    ("CompareOrder", PARAMS + "\n            || " + ROOT, ROOT + "\n            || " + PARAMS,
     PARAMS_RULE + ",\n  " + ROOT_RULE, ROOT_RULE + ",\n  " + PARAMS_RULE,
     "(run (hold snap {challenge with root := snap.marker})).calls = [.context,.domain]"),
    ("MismatchReason", "return Err(DataError::RecordMismatch)", "return Err(DataError::WrongKey)",
     COMPARISONS, COMPARISONS.replace(".recordMismatch", ".wrongKey"),
     "(run (hold snap {challenge with observedRoot := none})).reason = some .recordMismatch"),
    *((name, native, native.replace("!=", "=="), model, model.replace("!=", "=="), HOLD)
      for name, native, model in [
          ("Parameters", PARAMS, "q.params != parameters s"),
          ("Root", ROOT, "q.root != s.root"),
          ("Fingerprint", "context.cf != *commit.content_fingerprint.as_bytes()",
           "q.fingerprint != s.fingerprint"),
          ("Absence", "absence.root() != Some(context.marker_set_root)",
           "q.observedRoot != some q.markerRoot"),
      ]),
)

# Residual guards over pieces imported from the encoder. Their meanings
# stay under that package's original checks.
RESIDUAL = (
    ("Status", "if current.checked_tip() != self.tip {", "if current.checked_tip() == self.tip {"),
    ("Spent", "Err(DataError::Spent)", "Err(DataError::WrongTip)"),
    ("Quote", "FeeClass::Data.quote(self, requested)", "FeeClass::Data.quote(self, None)"),
    ("AmountFault", "FeeError::Amount => Self::Fee,", "FeeError::Amount => Self::FeeRange,"),
    ("Amount", "self.0.to_be_bytes()", "self.0.to_le_bytes()"),
    ("Marker", "&tx.marker != record.commit()", "&tx.marker == record.commit()"),
    ("Exact", "?.to_bytes() != tx.fee", "?.to_bytes() == tx.fee"),
    ("Packet", "&tx.party[12..]", "&tx.party[11..]"),
)

FALSE_CLAIMS = (
    ("WrongTip", "(expect 1 10).verdict.reason = some .spent", "a spend taking priority over a stale tip"),
    ("OtherNetwork", "(expect 2 8).verdict.reason = none", "an equal hash on a different network"),
    ("Spend", "(expect 2 11).verdict.reason = some .fee", "a fee check before the spent check"),
    ("Zero", "(expect 2 3).verdict.reason = none", "a zero fee"),
    ("Reserve", "(expect 1 2).verdict.reason = some .fee", "rejecting the inclusive reserve"),
    ("TooMuch", "(expect 1 4).verdict.reason = none", "one wei above the reserve"),
    ("OwnerQuote", "(expect 1 12).verdict.reason = some .feeCover", "pricing a refused owner"),
    ("Header", "(expect 2 14).verdict.calls = [.owner]", "omitting the failed quote call"),
    ("Mismatched", "(expect 1 24).verdict.reason = some .fee", "early rejection of a successful quote"),
    ("Repriced", "(expect 2 24).submitted = some none", "submitting after a different successful quote"),
    ("Context", "(expect 3 1).verdict.calls = [.context,.domain]", "reading the domain after context failure"),
    ("BeforeContext", "(expect 3 13).verdict.reason = some .invalidContext", "context before tip"),
    ("Domain", "(expect 3 4).verdict.reason = none", "ignoring the genesis domain"),
    ("Version", "(expect 3 3).verdict.reason = none", "accepting the wrong version"),
    ("Witness", "(expect 3 7).verdict.reason = none", "a missing absence root"),
    ("FreshRoot", "(expect 3 8).verdict.reason = none", "a different absence root"),
    ("WrongOwner", "(expect 3 17).verdict.reason = some .wrongKey", "ownership before witness"),
    ("WrongRecord", "(expect 3 19).verdict.calls = [.context,.domain,.witness]",
     "checking a witness after a fingerprint mismatch"),
)
