"""Check wire-to-recovery and payment correspondence using fresh sibling proofs."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
projection = runpy.run_path(str(HERE / "project.py"))
admission = runpy.run_path(str(HERE.parent / "coinadmission/check.py"))
reader = runpy.run_path(str(HERE.parent / "receiptread/check.py"))
require = bridge["require"]
rules = projection["CONTROLS"]
CHANGES, FALSE_CLAIMS, PRELUDE = (rules[name] for name in ("CHANGES", "FALSE_CLAIMS", "EXAMPLES"))

MODULES = (
    "WireTypes ExtractedWire WireRecords WireLogs WireBytes WireHistory WireOrder WirePayment WireReplay "
    "WireCases"
).split() + [f"ObservedWire{i}" for i in range(8)]
GENERATED = {f"Ghost.CoinVisitor.native{i}" for i in range(31)}
REQUIRED = {"Ghost.CoinVisitor." + name for name in (
    "accepted afterReplacement allParsed allRoots asNumber atIndex authorizedAtTip badBatch blockStart "
    "blockedAtSubmission byteWidth checkedAll checkedBatch checkedIndex commitBytes commitFields "
    "eachParsed entryIff exactOccurrence fitsWord fixedWord globalIndex header leafLabels ledgerIff "
    "legacyIff logWidths loweredIff markBytes markerEntry noPartial openingSource ordered packetOrder "
    "paidCommit perReceipt rawBudget rawOpening rawReplay rawToPacket receiptFirst retainedOrRaw "
    "retainedPackets revealFields rootAndOrder rowOrigin secondTopic seenAppend seenAtTip seenIff "
    "selectRow shortNote spacing spentEncoding tipStatus topicWidth uniqueAtTip validSpend visitIff "
    "visits wirePosition"
).split()}


def parents(work, bad):
    # The payment check also binds its imported recovery, plan and reveal
    # encoder. Use those same fresh modules, including the shared range.
    admission["parents"](work, bad)
    needed = {
        "coinadmission": admission["MODULES"][:admission["MODULES"].index("PayOrigin") + 1],
        "receiptread": reader["MODULES"][:reader["MODULES"].index("ReadBlock") + 1],
        "coinrecovery": ["CoinObserved", "CoinFixtures"],
    }
    for package, names in needed.items():
        root = work.parent / package
        for module in names:
            filename = module + ".lean"
            obj = module + ".olean"
            text = (root / filename).read_text()
            if module == "CoinObserved":
                require(projection["digest"](text) == projection["RECOVERY"]["OBSERVATIONS"],
                        "Review imported coin examples")
            elif filename in admission["projection"]["PINS"]:
                admission["projection"]["pinned"](root, filename)
            elif filename in projection["READER"]["PINS"]:
                projection["READER"]["pinned"](root, filename)
            else:
                folder = "headerparse" if module.startswith("Header") else package
                require(text == (HERE.parent / folder / filename).read_text(), f"Review {filename}")
            shutil.copyfile(root / obj, work / obj)
            shutil.copyfile(root / obj, bad / obj)


def controls(work, bad):
    base = "import ExtractedWire\n" + PRELUDE
    base += "".join(f"example : {claim} := by decide\n" for *_, claim in CHANGES)
    (bad / "Baseline.lean").write_text(base)
    bridge["run"]([*bridge["LEAN"], "Baseline.lean"], bad, LEAN_PATH=str(bad))
    for label, *_, claim in CHANGES:
        variant = (work / label / "ExtractedWire.lean").read_text()
        test = f"Altered{label}.lean"
        (bad / test).write_text(variant + PRELUDE + f"example : {claim} := by decide\n")
        bridge["must_reject"](bad, test, f"the altered {label} rule")
    bridge["reject_examples"](bad, "import WireCases\n" + PRELUDE, FALSE_CLAIMS)


def main(work):
    parts = projection["source"]()
    require(projection["source_digest"](parts) == projection["SOURCE"], "Review changed sources")
    for name, text in parts.items():
        require((work / name).read_text() == text, f"Review staged {name}")
    require((work / "parser/src/main.rs").read_bytes() == (HERE / "extract.rs").read_bytes(),
            "Review receipt transfer translation")
    for name in projection["PINS"]:
        projection["pinned"](work, name)
    projection["changes"](work, parts)
    bad = work / "negative"
    bad.mkdir()
    parents(work, bad)
    seen = set()
    for module in MODULES:
        source, obj = module + ".lean", module + ".olean"
        if source not in projection["PINS"]:
            shutil.copyfile(HERE / source, work / source)
        log = bridge["run"]([*bridge["LEAN"], "-o", obj, source], work, LEAN_PATH=str(work))
        seen.update(bridge["check_axioms"](log, module))
        shutil.copyfile(work / obj, bad / obj)
    expected = REQUIRED | GENERATED
    require(seen == expected, f"Review transfer results {sorted(seen ^ expected)}")
    controls(work, bad)
    print(f"Checked {len(REQUIRED)} local results, {len(GENERATED)} compiled cases, "
          f"{len(CHANGES)} rule changes and {len(FALSE_CLAIMS)} false claims.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check.py WORK")
    main(Path(sys.argv[1]).resolve())
