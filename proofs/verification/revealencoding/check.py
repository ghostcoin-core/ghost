"""Check the staged AST projection, compiled comparisons and Lean results."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
projection = runpy.run_path(str(HERE / "project.py"))
require = bridge["require"]
MODULES = (
    "EncodingTypes ExtractedEncoding EncodingChecks EncodingCalls EncodingLayout EncodingSlices "
    "EncodingResult EncodingFixtures ObservedEncoding EncodingExamples"
).split()

REQUIRED = {"Ghost.RevealEncoding." + name for name in (
    "fixedLayout passed firstFailure stopPass coinRecovery dataRecovery depthIff checkedRoot rootReuse "
    "coinChecks dataChecks wholeFee dataUpperZero coinUpperZero differentCoinRoot differentDataRoot "
    "coinInput coinBeforePrice dataInput whenCalled ancestorIff coinQuoteIff dataQuoteIff coinTrackIff "
    "dataTrackIff noDataLookup coinHeader dataHeader headerSize growOnly padded payloadSize coinWrites "
    "purposeWord dataWrites coinLength dataLength splitExact coinSlices dataSlices proofOffsets coinTail dataTail "
    "finishIff coinIff dataIff trackedIff coinTracked dataTracked failedBeforeTrack coinError dataError "
    "wrongCoinNetwork staleData spentBeforeNetwork sameRoot noOversizedCoin noOversizedData Fixture.compiledRows"
).split()}

FALSE_CLAIMS = (
    ("Empty", "(expected 0 22).fault = none", "encoding an empty coin"),
    ("Waiting", "(expected 0 23).fault = none", "encoding a coin without settlement"),
    ("Position", "(expected 0 26).fault = none", "a different coin position"),
    ("ExactDepth", "(expected 0 27).fault = some .recordMismatch", "excluding the two-block boundary"),
    ("Young", "(expected 0 28).fault = none", "a one-block-old replacement root"),
    ("Underflow", "(expected 0 29).calls = [.ancestor 0]", "a lookup after checked subtraction failed"),
    ("Absent", "(expected 0 30).fault = none", "a missing checked header"),
    ("Other", "(expected 0 31).fault = none", "a different historical root"),
    ("Selected", "(expected 0 32).fault = some .recordMismatch", "requiring history for the same root"),
    ("Maximum", "(expected 0 35).fault = none", "wrapping the depth check near u64 maximum"),
    ("Capacity", "(expected 0 4).fault = some .proofSize", "the claim that an exactly full proof fails"),
    ("TooLong", "(expected 2 5).fault = none", "a proof one byte too long"),
    ("Stale", "(expected 1 7).fault = none", "a data record at another tip"),
    ("Upper", "(expected 1 11).fault = none", "checking only the low half of the fee word"),
    ("Precedence", "(expected 2 18).fault = some .wrongTip", "checking the proof network before spent status"),
    ("FeeFirst", "(expected 0 21).fault = some .proofSize", "checking proof size before pricing"),
    ("Fingerprint", "(expected 2 22).fault = none", "changing the revoked fingerprint"),
    ("DataRoot", "(expected 1 23).fault = none", "applying the coin ancestor rule to data"),
    ("Quoted", "(expected 1 24).fault = none", "a returned fee that disagrees with the statement"),
    ("Address", "(data 2 0).header.party = (data 2 0).party.take 20", "keeping the first twenty party bytes"),
    ("Padding", "resize [17,23] 4 0 = [17,23,0,1]", "a nonzero padding byte"),
)


def check(work):
    digest = projection["digest"]
    source = projection["production"]()
    require(digest(source) == projection["PIN"] and (work / "production.rs").read_text() == source,
            "Changed staged Rust input")
    for staged, local in (("main.rs", "driver.rs"), ("parser/src/main.rs", "extract.rs")):
        require((work / staged).read_bytes() == (HERE / local).read_bytes(), f"Changed {local}")
    program = (work / "ExtractedEncoding.lean").read_text()
    require(digest(program) == projection["LOWERED"], "Changed translation")
    require(digest((work / "ObservedEncoding.lean").read_text()) == projection["OBSERVED"],
            "Changed observations")
    bad = work / "negative"
    bad.mkdir()
    seen = set()
    for module in MODULES:
        name = module + ".lean"
        if module not in ("ExtractedEncoding", "ObservedEncoding"):
            shutil.copyfile(HERE / name, work / name)
        obj = module + ".olean"
        log = bridge["run"]([*bridge["LEAN"], "-o", obj, name], work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](log, module))
        shutil.copyfile(work / obj, bad / obj)
    require(seen == REQUIRED, f"Changed encoding results {sorted(seen ^ REQUIRED)}")
    # Recheck an actual translated AST change through the kernel, independent of the pin.
    altered = (work / "BadPurpose.lean").read_text()
    require(altered != program and altered == program.replace(".revoke => 2", ".revoke => 3"),
            "Wrong purpose control")
    (bad / "Purpose.lean").write_text(altered + "\nopen Ghost.RevealEncoding\n"
                                      "example : purposeCode .revoke = 2 := by decide\n")
    bridge["must_reject"](bad, "Purpose.lean", "the altered Rust revocation code")
    bridge["reject_examples"](bad, "import EncodingExamples\n"
                              "open Ghost.RevealEncoding Ghost.RevealEncoding.Fixture\n", FALSE_CLAIMS)
    print(f"Checked {len(seen)} encoding results and rejected {1 + len(FALSE_CLAIMS)} false claims.")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
