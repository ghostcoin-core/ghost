"""Check native commitment payments, field retention, bounds, traces and counterexamples."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
projection = runpy.run_path(str(HERE / "project.py"))
require = bridge["require"]

MODULES = (
    "FundingTypes ExtractedFunding FundingGas FundingDecision FundingCallers FundingEnvelope "
    "FundingReplay ObservedFunding FundingExamples"
).split()

REQUIRED = {"Ghost.Funding." + name for name in (
    "coinRebuilt dataRebuilt publicCoin fileAndPayment streamAndPayment approved intentFirst "
    "coinAmount dataAmount separatePayments fundingFirst backupFirst lengthBeforeCopy "
    "parseBeforeFingerprint fingerprintBeforeOpen openFailure fileAccepted readerAccepted "
    "readerFailure readerShort checkedData affordable lowerLimit planError planAccepted firstError "
    "accepted exactFields safeBounds uniqueIntent raiseLimit compareExact mismatch noCall tooLong "
    "calledExactly propagates verified payment oneSignedIntent endianLength trimmedLength headerBound "
    "stringBound shortString integerBound frameBound canonicalFits canonicalRead amountReplay "
    "offerReplay responseReplay fileReplay readerReplay widths amounts reserveFits addresses schemes "
    "supported pricing wireSupported countBound charge chargeBounds partialSum exactGas gasRange "
    "gasFits checkedDebit multiplicationOverflow additionOverflow debitExact boundedCharge "
    "fixtureCharge compactFrame"
).split()}

# These declarations stand alone so each retranslated variant can be
# checked without importing the original definitions in ExtractedFunding.
TERMS = """
open Ghost.Funding
def t : Terms := ⟨7,List.replicate 32 1,List.replicate 20 2,1,23,7,7,1998713⟩
def i : Intent := coinIntent 7 17 (List.replicate 446 0)
def r := retain i t 285528 1998713
def signed : Signed := ⟨r.tx,1,t.sender,List.replicate 32 42⟩
def note : FileNote := ⟨3,[7]⟩
"""

ORIGINAL = {
    "Byte": "price 0 = 4",
    "Fee": "quoteWith i t 1784 = .ok r",
    "Limit": "debitCheck t 17 285528 = some 1998713",
    "Envelope": "(dispatch r 9902 (fun _ => .ok signed)).called = some ⟨7,t.genesis⟩",
    "Fields": "compareSigned r (.ok {signed with scheme := 3}) = .error .mismatch",
    "Rescue": "surcharge 4 = some 159232",
    "Content": "fromFile (.ok r) (some note) note none = .ok r",
}

FALSE_CLAIMS = (
    ("Amount", "amountOf (2^96) = some (2^96)", "accepting a 97-bit amount"),
    ("Coin", "approval i 7 18 false true = .ok i", "approving a changed coin amount"),
    ("Reserve", "(dataIntent 7 []).value = 0", "using the private data note amount for funding"),
    ("Entries", "coinEntry = dataEntry", "equating the two entry addresses"),
    ("Scheme", "surcharge 2 = some 62744", "accepting scheme two"),
    ("Zero", "payloadGas [0,1] = 32", "ignoring the lower zero-byte price"),
    ("Network", "quoteWith i {t with genesis := zeroGenesis, nonce := max64} 0 = .error .nonce",
     "selecting a nonce error before the missing genesis"),
    ("Nonce", "quoteWith i {t with nonce := max64, tip := 8} 0 = .error .fee",
     "selecting a fee error before the exhausted nonce"),
    ("Order", "quoteWith i {t with scheme := 2, tip := 8} 0 = .error .scheme",
     "selecting a scheme error before a fee error"),
    ("Under", "quoteWith i {t with limit := 1998712} 1784 = .ok r", "ignoring a one-wei shortfall"),
    ("Product", "debitCheck {t with fee := max128,limit := max128} 0 2 = some (max128 - 1)",
     "wrapping multiplication"),
    ("Sum", "debitCheck {t with fee := max128,limit := max128} 1 1 = some 0", "wrapping addition"),
    ("Size", "(dispatch r 9903 (fun _ => .ok signed)).result = .ok signed.hash", "calling past the envelope cap"),
    ("Auth", "compareSigned r (.error .signature) = .error .mismatch", "losing a verifier error"),
    ("Sender", "compareSigned r (.ok {signed with sender := List.replicate 20 9}) = .ok signed.hash", "changing the payer"),
    ("Access", "compareSigned r (.ok {signed with tx.access := [(List.replicate 20 9,[])]}) = .ok signed.hash",
     "adding a signed access list"),
    ("Hash", "compareSigned r (.ok signed) = .ok (List.replicate 32 43)", "returning a different hash"),
    ("Rebuilt", "recoveredCoin ⟨true,true,true,true,false⟩ true = true",
     "accepting a matching leaf with a changed public payload"),
    ("Tag", "recoveredData ⟨true,true,true,true,true⟩ ⟨true,0,0,true,true,false⟩ note = some note",
     "accepting a reserved data lookup tag"),
    ("Saved", "fromFile (.ok r) (some note) note (some ⟨none,some 2⟩) = .ok r",
     "ignoring a copy opening failure"),
    ("Stream", "fromReader (.ok r) (some note) (fun _ => .ok none) = .ok r",
     "ignoring a missing stream fingerprint"),
    ("Backup", "fromFile (.error .fee) none note none = .error .backup",
     "checking backup before the payment terms"),
)


def main(work):
    parts = projection["source"]()
    require(projection["source_digest"](parts) == projection["SOURCE"], "Changed payment source")
    for name, text in parts.items():
        require((work / name).read_text() == text, f"Changed {name} projection")
    for local, staged in (("driver.rs", "main.rs"), ("extract.rs", "parser/src/main.rs")):
        require((work / staged).read_bytes() == (HERE / local).read_bytes(), f"Changed {local}")
    program = (work / "ExtractedFunding.lean").read_text()
    cases = (work / "ObservedFunding.lean").read_text()
    require(projection["digest"](program) == projection["PROGRAM"], "Changed Rust projection")
    require(projection["digest"](cases) == projection["CASES"], "Changed compiled observations")
    bad = work / "negative"
    bad.mkdir()
    seen = set()
    for module in MODULES:
        source = module + ".lean"
        if module not in ("ExtractedFunding", "ObservedFunding"):
            shutil.copyfile(HERE / source, work / source)
        obj = module + ".olean"
        output = bridge["run"]([*bridge["LEAN"], "-o", obj, source], work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](output, module))
        shutil.copyfile(work / obj, bad / obj)
    require(seen == REQUIRED, f"Changed funding results {sorted(seen ^ REQUIRED)}")

    # Check these same properties under the original projection as well.
    controls = "import ExtractedFunding\n" + TERMS
    controls += "".join(f"example : {prop} := by decide\n" for prop in ORIGINAL.values())
    (bad / "Baseline.lean").write_text(controls)
    bridge["run"]([*bridge["LEAN"], "Baseline.lean"], bad, LEAN_PATH=str(bad))
    require(set(ORIGINAL) == {c[0] for c in projection["CHANGES"]}, "Missing source control")
    for label, _, _, _, before, after in projection["CHANGES"]:
        variant = (work / label / "ExtractedFunding.lean").read_text()
        require(variant == projection["alter"](program, before, after), f"Changed {label} projection")
        require((work / label / "ObservedFunding.lean").read_text() != cases, f"No change for {label}")
        name = f"Changed{label}.lean"
        (bad / name).write_text(variant + TERMS + f"example : {ORIGINAL[label]} := by decide\n")
        bridge["must_reject"](bad, name, f"the modified Rust {label} decision")
    bridge["reject_examples"](bad, "import FundingExamples\n" + TERMS, FALSE_CLAIMS)
    print(f"Checked {len(seen)} payment results, {len(ORIGINAL)} altered decisions and "
          f"{len(FALSE_CLAIMS)} false claims.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
