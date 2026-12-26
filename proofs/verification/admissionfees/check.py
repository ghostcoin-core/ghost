"""Replay concrete prices against the checked coin and/or data release rules."""

from pathlib import Path
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
projection = runpy.run_path(str(HERE / "project.py"))
coin = runpy.run_path(str(HERE.parent / "coinadmission/check.py"))
data = runpy.run_path(str(HERE.parent / "dataadmission/project.py"))
header = projection["HEADER"]
require = bridge["require"]
rules = projection["CONTROLS"]
CHANGES, FALSE_CLAIMS, PRELUDE = (rules[name] for name in ("CHANGES", "FALSE_CLAIMS", "EXAMPLES"))

COMMON = "FeeTypes ExtractedFees FeeHeaders FeeChecks FeeWindows FeeAdapter FeeCases ObservedFees".split()
SHARED = {
    "bundle": "Schedule Window Fees Match",
    "quotes": "NextPrice Agreement Reuse WalletPrice",
}
BASE = {"Ghost.Bundle." + s for s in (
    "windowRange windowBounded lastWindow genesisWindow quoteGrows nominalExact nominalCeiling "
    "nominalMonotone uniquePrice priceUp validQuote ceilingSafe burnCovers nominalCovered coverIff "
    "exactSplit uncut absorbed exactMatch singleChoice noLongWalk matchedSplit"
).split()} | {"Ghost.Quote." + s for s in (
    "neutral childAgreement falling rising headroom nativeRange first preceding hasPrevious computed "
    "inclusionCover acceptedOfNode nodeOfAccepted agreement acceptedCover windowEnds safeNumbers freshFee "
    "nextSameWindow beforeRollover carryWindow reuse expired currentAtRollover classBounds positivePrice "
    "safeQuote exactNative nativeNode dataReserve coinFields"
).split()}
DATA_BASE = {"Ghost.DataAdmission." + s for s in (
    "allGates afterPrefix firstError callsAtFailure allCalls pass statusIff quoteIff feeIff releaseIff "
    "holdIff successfulRequest successfulHold stale alreadySpent beforeOwner ownerBeforePrice beforeWitness "
    "missingRoot requestWords feeBytes feeUnique packetWidths sharedFeeError sharedStatus sameStatus "
    "approvalIff submissionIff singleTip differentQuote packetFields"
).split()}
REQUIRED = {"Ghost.AdmissionFees." + name for name in (
    "accounted amountWord arithmetic bounds carry checkIff checkedArithmetic coinLaunch coinLifecycle "
    "coinPrice coinSubmission compactExact costly coveredIff currentOffer currentValue dataLaunch "
    "dataRepricing dataReturns dataSubmission exactlyChecked formula fresh freshIndex indexWidth legalIff "
    "liveNode malformedAt matchIff maximumWord missingAt missingPrevious nearby newAtRollover nodeIff "
    "notRecognized notSeen numericCheck prepareIff present priceOfPacket priorIff priorIndex priorValue "
    "quoteError quoteInjective quotedCoin rawCoin rawData readAt recognized recorded replacement "
    "repriceIff requestIff requested sameData sameFee sameWindow selectedPresent sevenFields sevenHeaders "
    "stepFits stillCovered subtraction tailIndex toPrice words"
).split()}
GENERATED = {f"Ghost.AdmissionFees.native{i}" for i in range(41)}
COIN = {"Ghost.AdmissionFees." + name for name in (
    "coinPrice coinLaunch quotedCoin coinSubmission coinLifecycle rawCoin"
).split()}
DATA = {"Ghost.AdmissionFees." + name for name in (
    "dataReturns dataLaunch dataSubmission sameData dataRepricing rawData"
).split()}


def compile_module(work, module):
    source, obj = module + ".lean", module + ".olean"
    log = bridge["run"]([*bridge["LEAN"], "-o", obj, source], work, LEAN_PATH=str(work))
    return bridge["check_axioms"](log, module)


def reuse(work, folder, module):
    source = folder / (module + ".lean")
    obj = folder / (module + ".olean")
    checked = folder / "negative" / obj.name
    # All project parents copy the checked object into their control
    # directory. Require that exact copy, a current build and the same
    # transitive inputs the importer saw. Lean runs with trust level zero.
    require(obj.is_file() and checked.is_file(), f"Missing checked object {module}")
    built = obj.stat().st_mtime_ns
    require(source.stat().st_mtime_ns <= built <= checked.stat().st_mtime_ns,
            f"Stale object {module}")
    content = obj.read_bytes()
    require(content == checked.read_bytes(), f"Changed checked object {module}")
    for line in source.read_text().splitlines():
        if line.startswith("import ") and line != "import Std":
            dep = line.removeprefix("import ") + ".olean"
            local = folder / dep
            require(local.stat().st_mtime_ns <= built and local.read_bytes() == (work / dep).read_bytes(),
                    f"Stale input {dep} for {module}")
    (work / obj.name).write_bytes(content)


def pricing(work):
    # The ledger job has already checked both packages. A smaller client
    # or records job can build the required eight static modules directly.
    for package, names in SHARED.items():
        folder = work.parent / package
        prior = any((folder / (n + ".olean")).exists() for n in names.split())
        for module in names.split():
            name = module + ".lean"
            source = HERE.parent / package / name
            if prior:
                require((folder / name).read_bytes() == source.read_bytes(), f"Review checked {name}")
                reuse(work, folder, module)
            else:
                shutil.copyfile(source, work / name)
                compile_module(work, module)
        if prior:
            print(f"Reused checked {package} modules.")
    printed = "".join(f"#print axioms {n}\n" for n in sorted(BASE))
    (work / "CheckedPricing.lean").write_text("import WalletPrice\n" + printed)
    seen = compile_module(work, "CheckedPricing")
    require(seen == BASE, f"Review imported quote results {sorted(seen ^ BASE)}")


def parents(work, with_coin, with_data):
    # Each imported object is produced by a checked sibling in the same
    # run. Bind its source to the reviewed static or generated text.
    imported = {
        "headerparse": ("HeaderTypes ExtractedHeader HeaderInteger HeaderPrefix HeaderSpans HeaderScan "
                        "HeaderRules HeaderDecode HeaderReaders").split(),
        "revealencoding": coin["PARENTS"]["revealencoding"],
    }
    if with_coin:
        imported["coinrecovery"] = coin["PARENTS"]["coinrecovery"]
        imported["coinadmission"] = ("ClaimPolicy PayTypes ExtractedPayment PayChecks PayNumbers "
                                     "PayChoices PayPacket").split()
    admission = coin["projection"]
    for package, modules in imported.items():
        folder = work.parent / package
        for module in modules:
            name = module + ".lean"
            checked = (folder / name).read_text()
            if module == "ExtractedHeader":
                require(header["digest"](checked) == header["TRANSLATION"], "Review full header decoder")
            elif module == "ExtractedEncoding":
                require(admission["digest"](checked) == admission["ENCODING"]["LOWERED"],
                        "Review encoding projection")
            elif module == "CoinLinks":
                require(checked == admission["RECOVERY"]["shared"](), "Review range rules")
            elif module == "ExtractedPayment":
                admission["pinned"](folder, name)
            else:
                src = "claim" if module == "ClaimPolicy" else package
                require(checked == (HERE.parent / src / name).read_text(), f"Review checked {name}")
            reuse(work, folder, module)

    pricing(work)
    if with_data:
        # The visitor carries its own receipt-only projection of ExtractedHeader.
        # No visit declarations are used in this prefix of the data package.
        # Recheck the prefix against the full header decoder, without loading
        # two incompatible objects under one module name.
        folder = work.parent / "dataadmission"
        seen = set()
        for module in "AdmissionTypes ExtractedAdmission AdmissionOrder AdmissionRules AdmissionWire".split():
            name = module + ".lean"
            text = (folder / name).read_text()
            if module == "ExtractedAdmission":
                data["pinned"](folder, name)
            else:
                require(text == (HERE.parent / "dataadmission" / name).read_text(), f"Review {name}")
            if module == "AdmissionTypes":
                text = projection["replace"](text, "import VisitOpenings\n", "import HeaderReaders\n")
            (work / name).write_text(text)
            seen.update(compile_module(work, module))
        require(seen == DATA_BASE, f"Review data admission results {sorted(seen ^ DATA_BASE)}")


def controls(work, with_coin, with_data):
    bad = work / "negative"
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    base = "import ExtractedFees\n" + PRELUDE
    base += "".join(f"example : {claim} := by decide\n" for *_, claim in CHANGES)
    (bad / "Baseline.lean").write_text(base)
    bridge["run"]([*bridge["LEAN"], "Baseline.lean"], bad, LEAN_PATH=str(bad))
    for label, *_, claim in CHANGES:
        variant = (work / label / "ExtractedFees.lean").read_text()
        test = f"Altered{label}.lean"
        (bad / test).write_text(variant + PRELUDE + f"example : {claim} := by decide\n")
        bridge["must_reject"](bad, test, f"the altered {label} rule")
    bridge["reject_examples"](bad, "import ObservedFees\n" + PRELUDE, FALSE_CLAIMS)
    count = len(FALSE_CLAIMS)
    if with_coin:
        bridge["reject_examples"](bad, "import FeeCoinCases\n" + PRELUDE, rules["COIN_FALSE"])
        count += len(rules["COIN_FALSE"])
    if with_data:
        bridge["reject_examples"](bad, "import FeeDataCases\n" + PRELUDE + rules["DATA_EXAMPLES"],
                                  rules["DATA_FALSE"])
        count += len(rules["DATA_FALSE"])
    return count


def main(work, mode="both"):
    require(mode in {"both", "coin", "data"}, "Expected coin, data or both")
    with_coin, with_data = mode != "data", mode != "coin"
    require(not any(work.glob("*.olean")) and not (work / "negative").exists(),
            "Use a fresh fee projection directory")
    parts = projection["source"]()
    require(projection["source_digest"](parts) == projection["SOURCE"], "Review fee sources")
    for name, text in parts.items():
        require((work / name).read_text() == text, f"Review staged {name}")
    require((work / "parser/src/main.rs").read_bytes() == (HERE / "extract.rs").read_bytes(),
            "Review fee translation")
    for name in projection["PINS"]:
        projection["pinned"](work, name)
    linked = projection["linked_source"](parts)
    require(projection["source_digest"](linked) == projection["LINKED"], "Review linked sources")
    for name, text in linked.items():
        require((work / "linked" / name).read_text() == text, f"Review linked {name}")
    projection["changes"](work, parts)
    parents(work, with_coin, with_data)
    modules = list(COMMON)
    expected = set(REQUIRED)
    generated = set(GENERATED)
    if with_coin:
        modules += ["FeeCoin", "FeeCoinCases", "ObservedCoinFees"]
        generated.update(f"Ghost.AdmissionFees.builtCoin{i}" for i in range(18))
    else:
        expected -= COIN
    if with_data:
        modules += ["FeeData", "FeeDataCases", "ObservedDataFees"]
        generated.update(f"Ghost.AdmissionFees.builtData{i}" for i in range(36))
    else:
        expected -= DATA
    expected.update(generated)
    seen = set()
    for module in modules:
        name = module + ".lean"
        if name not in projection["PINS"]:
            shutil.copyfile(HERE / name, work / name)
        seen.update(compile_module(work, module))
    require(seen == expected, f"Review fee results {sorted(seen ^ expected)}")
    false = controls(work, with_coin, with_data)
    print(f"Checked {mode} admission using {len(expected - generated)} local results, "
          f"{len(GENERATED)} fee histories, {len(generated - GENERATED)} native attempts, "
          f"{len(CHANGES)} changed rules and "
          f"{false} false claims.")


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3):
        raise SystemExit("usage: check.py WORK [coin|data|both]")
    main(Path(sys.argv[1]).resolve(), *sys.argv[2:])
