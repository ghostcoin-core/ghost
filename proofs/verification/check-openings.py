"""Rebuild both statement projections in isolation and check the Lean proofs."""

import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MODULES = (
    "FieldLaw RevealEquations Conservation AmountProfiles MappedCells MappedWords ProfileRows EmptyPolicy ProfileBalance ProfileTrail ProfileExamples "
    "MarkerStep SpendOnce OpeningLayout NodeWire "
    "Opening Wire Retained Accounting Leaf Membership Identity Change Interval Index Holding Content Binding "
    "FrontStep TaggedInput FrontInvariant FrontRoot FrontPath FrontCount FrontArchive FrontHistory "
    "FrontSelect FrontRead FrontStore FrontBoundary FrontMachine FrontSkip FrontRestore FrontAnchor FrontWork "
    "Sample SampleValues Examples Outcomes BoundCases RootStep RootIndex Branch BranchCases "
    "ExecutionStep Journal Execution Isolation Calls CallHistory Notices Receipt ReceiptEncoding "
    "RuleLayout RuleCells RuleSelection RuleRange RuleMatch RuleAuthority RuleSample RuleWitnesses RuleCases "
    "FrameLayout StatementHeaders ReadFields DomainPacket AdapterOrder FrameReader FrameNode FrameRoutes RoutedFrame FrameBinding "
    "JournalCases ReceiptCases PositionStep Position TrieWalk Included TrieDecode TrieCases Presentation "
    "Funds Money Postings Settled Solvent Reconcile Books BackedInput Withdrawals CashChain CashCases "
    "Deposit Origin Observed PackedRows LeafCases PathCases BoundRows DepositCases FundedCases SeriesCases FrontFunding FrontExamples"
).split()
REQUIRED = {
    *("Ghost.Frame." + t for t in (
        "checkedLayouts headerCodes distinctCodes sharedPrefix purposeCodes shortCode decodeCode "
        "decodeTag decodeFields networkWidth networkValue fieldsWidth decodePacket framed "
        "distinctIntent chainSpecific dataChoice boundFields completeOrder orderedFields readOrder "
        "adapterWidth adapterSizes adapterCodes adapterExact adapterUnique exactBytes "
        "partitionNetwork partitionParts readFrame readBack readSources coinSource holdSource "
        "dataSource publishSource revokeSource embeddedBytes mapSplit mapOrder positionBytes "
        "actualBody coinBytes dataBytes holdBytes parameterRoutes fullArgument paymentRoute "
        "holdingRoute publishRoute withdrawRoute sameMessage sameIntent sameArguments intentBound "
        "releaseDiffers sampleFits sampleIgnoresNoField exampleData "
    ).split()),
    *("Ghost.Rule." + t for t in (
        "layout visibleRows binary mode preserved carriedBit ruleBytes overrideBytes overridePresent "
        "effectiveInput plain rulePresent packedByte readBound namedBytes chosenBytes digestByte "
        "enabledRule enabledAuth running requiredSum requiredByte digestPartInjective selection "
        "emptyDesignated coinRule fundedRule originalRule noOverride differentDigest "
        "restrictedCannotPay sampleBounds sampleBits sampleStable twoReports offCase onCase "
        "offReports onReports offPays onPays "
    ).split()),
    *("Ghost.Variants." + t for t in (
        "positions sourceBound canonical byteBound sameLimb constant sameBit sameOctet movePrivate "
        "outByte feeByte sameAmount privateWord publicWords ordinaryAligned legacyAligned "
        "policyAligned scaleAligned normalize policyByte zeroPair policyEmpty reconcile legacyMoney "
        "ordinaryMoney scaleMoney policyMoney noHiddenChange feeBound tight residual anyMoney "
        "wholeTrail noNewValue afterPolicy afterAllFees cannotAffordMore sampleOrdinary sampleLegacy "
        "samplePolicy sampleScale mixedExample payWithChange "
    ).split()),
    *("Ghost.Opening.Frontier." + t for t in (
        "retainedFunding coinAppend dataAppends "
        "beforeLast siblingsSupplyLeft restoreSnapshot restoredRoot replayCorrect replayFromLast replayFromEmpty "
        "finishEven carryReadback endFold seedReadback equalSiblings anchorAccepted verifiedReplay "
        "resumeReplay potentialBound paidCarry exactWork boundedWork releaseWork "
        "feedAll taggedBytes sameTagInput splitInput emptyTagPrefix coinTagPrefix dataTagPrefix "
        "emptyDigest parentDigest "
        "runBound skippedBit firstSet tableBound liveAtStart dropEmpty sharedFold sharedReadback "
        "emptyRun emptyCost completedCost exactSavings releaseExamples "
        "pushLoopMatches rootLoopMatches atMostDepth exitsFull readsBound fixedDepth "
        "initialTape storeHere storeEarlier tapeStep newlyAdded headCoherent lastInTree locate "
        "historicalPath nextAgrees legal roomNext advances rolled fullNow justFilled nextBlock "
        "noMore retains endsHonest oldLeaves replayAdds uniqueLocations finalLeaf sizeLimit "
        "leafCapacity start restrict mergePatch modelStep lowBit pathPosition shortProof folded "
        "authenticated atPosition fitsWord selects readFull readLive Reads.here Reads.carry "
        "Live.climbs sameRoot sameCheck compress complete padding partialRoot readRoot extended "
        "noWrite overwrite unfiltered storeSlot storeFinal stores sameApply "
    ).split()),
    *("Ghost." + t for t in "amountBytes conservation sequenceConservation emptyCannotPay".split()),
    *("Ghost.Journal." + t for t in (
        "restore removeLog popPush pushed rewinds rollback applyAppend saveAppend nested retrySame repeated "
        "exitsGuarded markBeforeDebit stopsRestore tailRun allOrNone ordinaryGuard rejected accepted resolved discarded "
        "separate unrelated pushMark pushLog quietOne quietMany onePhase projected spendEffects depositEffects"
    ).split()),
    *("Ghost.Root." + t for t in (
        "locate lowest keepEarlier dropFirst moveIsRebuild atFork probePrefix answer eligible orphanExcluded "
        "backedByHeader stillChecksOnSide movingView mismatchedEntry faultRefused walkOK fallback "
        "lookupBounds canonicalCost canonicalHit"
    ).split()),
    *("Ghost.Spend." + t for t in (
        "recordedOccupied recordedOnce accounting spendOnce alreadyUsed consumed "
        "releaseExcludesRevoke firstWins separateAccounts"
    ).split()),
    *("Ghost.Opening." + t for t in (
        "sameBytes sameDigest verifiedMarker privateHold framing headers amountFields connectMarker "
        "charged sameSlot rollback recorded retainedAttempt onePerOpening previouslyUsed uniqueWin "
        "dataExclusive claimExcludesPayout coinValue budget oneInputBudget feeSplit sharedBalance "
        "noPartialChange dataReserveSettlement recode commitmentFormats leafLink hiddenMessage "
        "actualChange actualInput equalLeaf traceRoot memberRoot sameOpening onePerCommitment "
        "recordMatches consumesChange changeBudget between exactInsert indexAgreement "
        "absenceExcludesSpend privateGap authenticatedInputs holdingUnspent holdingDoesNotSpend "
        "dataEffects noHoldAfterRetainedUse Sample.canonical Sample.stable Sample.constrains "
        "contentFormat dataContentMatches holdContentMatches sameContent purposeMeans decision "
        "logUnique revokeRulesOutRelease bindingFormat bindingDigest fieldsAgree paymentBound "
        "dataBound holdingBound differentPurpose separateDomains inHistory selectedRoot "
        "replayAppend branchState alignedAfter supportedAppend incomingRoots supportedSound origin "
        "checkedAfter checkedAlways retainedOrigin oneAfterReorg noReleaseAfterReorg "
        "requestChecked executedCall callOutcome failedCall publishCall logOutcome slotObservation mirror "
        "emittedCount checkedReplay checkedSound checkedStable emittedLogs journalOnce journalCommitment singleProjection ordinaryReplay markerExact usedExactly journalBudget positiveUsed "
        "noticeSlot oneCharge chargeLimit receiptAgreement sameTopic decisionUnique noSecondPurpose noticeOrigin noticeFor paymentNotice decisionNotice "
        "fieldBound fixedSame encodedField payloadLengths paymentBytes decisionBytes logDeterminesNotice differentLog "
        "standardType payloadWidth receiptLengths stringPayload listPayload logInjective sameBytesLog rootNotice "
        "positionRange encodedUnique readKey routeUnique fitsGas oneOrdinary "
        "rawSame uniqueWalk uniqueIndex presentNotAbsent keyLength indexDepth walkLength proofBound "
        "receiptSize encodedNotice receiptAt samePair pairBound txBytesAgree envelopeField sameCharge "
        "decodingProgress lookupBound bothBound "
        "unpackWord entrySlot retainedProof witnessedOnce samePresentedInput samePresentedBytes "
        "totalSplit amountWithin sumCredit sumDebit creditTwice "
        "counterKeys fundsPush fundsApplied updateSame wordExact increased decreased postAppend "
        "destinationExact markerSilent traceMoney orderedRun posted rejectedFunds "
        "depositOrder spendOrder paidTwice depositExact spendExact "
        "depositSafe settlementRange paidBook paymentSafe "
        "admissionProof oneLedger oneAccount oneStep "
        "coveredHistory allAccounts commonBook counterStep counterHistory outgoingReceipts hiddenAccount "
        "depositMessage backedOpening fundedBudget openDeposit "
        "retainedUses receivedSeries removedSeries eligibleSeries "
        "oneWithdrawal linkedSeries fromDeposit paidAccounts "
        "depositSizes depositEntry payloadUnique receiptSizeOfDeposit depositUnique "
        "recordedDeposit depositDispatch originAmount depositWitness"
    ).split()),
    *("Ghost.Opening.Samples." + t for t in (
        "coinFields dataFields checkedPayments checkedData allReachable alternatives charges "
        "actualWins exactChange changePaid positiveSpend retainedExamples "
        "exampleContent releaseContent coinsBound actionsBound alternativeBindings "
        "startOK takesPayment takesReplacement observedReorg droppedRoot singlePaid commitThen "
        "checks validCalls trialEntry realTrial ordinaryRetries receiptTrial paymentMatches decisionMatches distinctReceipts "
        "observedDigests firstTwoSteps mixedTerminal mixedProof mixedReached differentPosition "
        "refundAndRetry coversDeposit coversFirst coversSecond cashCovered cashBacked installmentChecked exampleDepositChecked creditsInjected sameAccount dataNoPayout "
        "markerFits coinObservations dataObservations checkedRows "
        "unpackOctet blockByte linkWord bodyWord "
        "leafRecord coinInputs dataInputs coinOutputs "
        "checkedLevel coinLevels dataLevels coinMembers dataMembers "
        "compactBinding bindCoins bindData memberPackets "
        "parsedExamples reportedExamples originPlaces "
        "digestReported sameFunding paymentOrigin dataFunding saltsMatch openingPosition fundedAlternatives previousSibling "
        "followsRecord bothLinks attestedSeries recordedLeaf checkedChain fullProjection"
    ).split()),
}
LEAN = ["lean", "-j1", "-t0", "-DmaxRecDepth=8192", "-DwarningAsError=true"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(args, directory, **env):
    result = subprocess.run(args, cwd=directory, env={**os.environ, **env},
                            stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def rust(work, node, lib, mode):
    root = work / mode
    root.mkdir()
    dest = root / "proofs"
    run([sys.executable, "-B", HERE / "stage-opening.py", mode, node, lib, dest], root)
    projection = root / "OpeningLayout.lean"
    out = run(["cargo", "test", "--locked", "--lib", "--",
               "air::amount_check::", "--test-threads=1"], dest,
              GHOST_PROJECTION=str(projection), CARGO_TARGET_DIR=str(root / "cargo"),
              CARGO_PROFILE_TEST_OPT_LEVEL="0", CARGO_PROFILE_TEST_DEBUG="0",
              CARGO_PROFILE_TEST_INCREMENTAL="false")
    for test in ("ordinary_amount_constraints_match_the_checked_equations",
                 "layer_check::layer_equations",
                 "bit_check::bit_equations",
                 "variant_check::amount_profiles",
                 "wire_check::root_frames",
                 "expand_check::expand_equations",
                 "opening_check::rule_check::rule_profile",
                 "opening_check::frame_check::public_frames",
                 "hint_check::hint_equations",
                 "signed_check::signature_frames",
                 "opening_check::project_openings"):
        require(out.splitlines().count(f"test air::amount_check::{test} ... ok") == 1,
                f"{mode} did not execute {test}")
    require(projection.read_bytes() == (HERE / projection.name).read_bytes(),
            f"{mode} statement layout changed")
    require((root / "SampleValues.lean").is_file(), "Missing example traces")
    print(f"Checked the {mode} statement projection and all rows of seven synthetic cases.", flush=True)
    return projection


def check_axioms(log, name):
    found = set()
    for line in log.splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(r"'([\w.']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])", line)
        require(m, f"Unexpected output for {name}: {line}")
        deps = set(m[2].split(", ")) if m[2] else set()
        require(deps <= AXIOMS, f"{m[1]} uses unexpected axioms {deps - AXIOMS}")
        found.add(m[1])
    return found


def must_reject(bad, test, reason):
    result = subprocess.run([*LEAN, test], cwd=bad,
                            env={**os.environ, "LEAN_PATH": str(bad)},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False)
    require(result.returncode == 1 and "decide" in result.stdout and "false" in result.stdout,
            f"Expected Lean to reject {reason}.\n" + result.stdout)
    print(f"The kernel rejected {reason}.")


def reject_examples(bad, preamble, cases):
    for name, statement, reason in cases:
        test = name + ".lean"
        (bad / test).write_text(preamble + f"example : {statement} := by decide\n")
        must_reject(bad, test, reason)


def drift(work):
    # Mutate a *generated* source after all digest checks. The first
    # marker byte comes from the root in this copy. The route theorem
    # must reject it even with freshly rebuilt dependencies.
    bad = work / "mismatch"
    bad.mkdir()
    for name in ("Opening", "OpeningLayout", "MarkerStep", "SpendOnce", "FieldLaw",
                 "Conservation", "RevealEquations"):
        shutil.copyfile(work / f"{name}.olean", bad / f"{name}.olean")
    wire = (work / "NodeWire.lean").read_text()
    correct = "  if i < 64 then .envelope (11 + (i - 32)) else"
    require(wire.count(correct) == 1, "Review the changed marker mapping")
    change = "  if i = 32 then .envelope nodeRoot else\n" + correct
    (bad / "NodeWire.lean").write_text(wire.replace(correct, change))
    run([*LEAN, "-o", "NodeWire.olean", "NodeWire.lean"], bad, LEAN_PATH=str(bad))
    source = "import Opening\nimport NodeWire\n"
    # Reuse the exact mapping definitions in the theorem under test.
    route = (work / "Wire.lean").read_text()
    prefix = route[route.index("namespace Ghost.Opening"):route.index("theorem framing")]
    test = route[route.index("theorem coinMarkerRoute"):route.index("theorem coinRemainderRoute")]
    (bad / "Misrouted.lean").write_text(source + prefix + test + "\nend Ghost.Opening\n")
    must_reject(bad, "Misrouted.lean", "the deliberately misrouted marker byte")


def fork_drift(work):
    # Move the common ancestor outside the accepted interval in a
    # scratch copy and rerun the exact public boundary assertions.
    bad = work / "boundary"
    bad.mkdir()
    source = (work / "RootStep.lean").read_text()
    require(source.count("n ≤ fork") == 1, "Review the first-height comparison")
    (bad / "RootStep.lean").write_text(source.replace("n ≤ fork", "n < fork"))
    run([*LEAN, "-o", "RootStep.olean", "RootStep.lean"], bad, LEAN_PATH=str(bad))
    route = (work / "RootIndex.lean").read_text()
    test = route[route.index("theorem atFork"):route.index("theorem probePrefix")]
    (bad / "Excluded.lean").write_text(
        "import RootStep\nnamespace Ghost.Root\n" + test + "\nend Ghost.Root\n")
    must_reject(bad, "Excluded.lean", "the deliberately excluded common ancestor")


def recovery_drift(work):
    # The projected node now loses its rewind after a successful mark.
    # Use the original exit theorem with the modified projection.
    bad = work / "omission"
    bad.mkdir()
    for name in ("MarkerStep", "Journal"):
        shutil.copyfile(work / f"{name}.olean", bad / f"{name}.olean")
    source = (work / "ExecutionStep.lean").read_text()
    phase = "(.debitTotal, .restore)"
    require(source.count(phase) == 2, "Review the two reveal continuations")
    (bad / "ExecutionStep.lean").write_text(
        source.replace(phase, "(.debitTotal, .direct)", 1))
    run([*LEAN, "-o", "ExecutionStep.olean", "ExecutionStep.lean"], bad, LEAN_PATH=str(bad))
    source = (work / "Execution.lean").read_text()
    (bad / "NoUndo.lean").write_text(
        source[:source.index("theorem markBeforeDebit")] + "\nend Ghost.Journal\n")
    must_reject(bad, "NoUndo.lean", "the missing rollback after marking an input")


def scratch_copy(work, name):
    bad = work / name
    bad.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, bad / obj.name)
    return bad


def decision_drift(work):
    # Substitute release for revocation in a copy of the terminal check.
    # Earlier gas, marker, selected block, path and position stay fixed.
    bad = scratch_copy(work, "swapped")
    source = (work / "TrieCases.lean").read_text()
    field = "item := act false"
    require(source.count(field) == 1, "Review the mixed decision")
    (bad / "WrongDecision.lean").write_text(
        source[:source.index("theorem mixedProof")].replace(field, "item := act true") +
        "\nend Samples\nend Ghost.Opening\n")
    must_reject(bad, "WrongDecision.lean", "a release in place of the included revocation")


def balance_drift(work):
    # Model the second credit overwriting the earlier payout. Require
    # the posting correspondence itself to reject it, without the final
    # balance assertions from the example.
    bad = scratch_copy(work, "lost-credit")
    source = (work / "CashCases.lean").read_text()
    setup = source[:source.index("theorem refundAndRetry")]
    old = "else 502994297176621480"
    require(setup.count(old) == 1, "Review the combined credit example")
    check = source[source.index("def tracked"):source.index("theorem coversSecond")]
    (bad / "LostPayment.lean").write_text(
        setup.replace(old, "else 2994297176621480") + check + "\nend Samples\nend Ghost.Opening\n")
    must_reject(bad, "LostPayment.lean", "a tip overwriting the payout to the same account")


def position_drift(work):
    # Move just the leaf position in the recorded deposit from zero to
    # one. The big-endian position ends at byte seven of the log.
    bad = scratch_copy(work, "relocated")
    source = (work / "FundedCases.lean").read_text()
    check = source[source.index("theorem openingPosition"):source.index("theorem fundedAlternatives")]
    require(check.count("coinOrigin.loc") == 1, "Review the deposit position equation")
    (bad / "Moved.lean").write_text(
        "import FundedCases\nnamespace Ghost.Opening.Samples\n"
        "def moved := { coinOrigin with logData := coinOrigin.logData + 2^56 }\n" +
        check.replace("openingPosition", "movedPosition").replace("coinOrigin.loc", "moved.loc") +
        "\nend Ghost.Opening.Samples\n")
    must_reject(bad, "Moved.lean", "the correct deposit at a different position")


def frontier_drift(work):
    # With three leaves, the next append carries through levels zero
    # and one, then writes level two. Requiring just the common bits of
    # the counts would skip that destination.
    bad = work / "frontier"
    bad.mkdir()
    model = (work / "FrontSelect.lean").read_text()
    require(model.count(" ||| ") == 1, "Review the projected read mask")
    (bad / "Missing.lean").write_text(
        model.replace(" ||| ", " &&& ") +
        "\nexample : Ghost.Opening.Frontier.selected 32 3 2 = true := by decide\n")
    must_reject(bad, "Missing.lean", "a reader omitting the destination of a carry")
    for name, claim, reason in (
        ("Skipped", "firstLevel 32 4097 = 12", "skipping an occupied first level"),
        ("Depth", "firstLevel 14 0 = 64", "reading beyond the reduced-depth table"),
        ("Unaligned", "firstLevel 32 4096 = 13", "passing the first occupied subtree"),
    ):
        path = f"{name}.lean"
        (bad / path).write_text(
            model + "\nopen Ghost.Opening.Frontier\n" + f"example : {claim} := by decide\n")
        must_reject(bad, path, reason)


def amount_drift(work):
    bad = scratch_copy(work, "amount-offset")
    (bad / "Change.lean").write_text(
        "import ProfileExamples\nopen Ghost Ghost.Variants\n"
        "example : amount (hidden (sampleGrid policy) 960) = 4 := by decide\n")
    must_reject(bad, "Change.lean", "nonzero policy change in the projected example")
    (bad / "Offset.lean").write_text(
        "import ProfileExamples\nopen Ghost Ghost.Variants\n"
        "example : amount (published (samplePub policy) 163) = 3 := by decide\n")
    must_reject(bad, "Offset.lean", "reading a policy payout at the ordinary offset")


def rule_drift(work):
    bad = scratch_copy(work, "wrong-rule")
    (bad / "Plain.lean").write_text(
        "import RuleCases\nopen Ghost.Rule\n"
        "example : switch plainCase.tr = 1 := by decide\n")
    must_reject(bad, "Plain.lean", "using the override branch in the plain example")
    (bad / "NoRule.lean").write_text(
        "import RuleCases\nopen Ghost.Rule\n"
        "example : (∀ i, effective activeCase.tr i = 0) := by decide\n")
    must_reject(bad, "NoRule.lean", "an empty rule in the active example")


def frame_drift(work):
    bad = scratch_copy(work, "wrong-frame")
    (bad / "Mixed.lean").write_text(
        "import FrameBinding\nopen Ghost.Frame\n"
        "example : (wire (sample .withdraw 0)).head? = some 2 := by decide\n")
    must_reject(bad, "Mixed.lean", "a release prefix for a data revocation")
    (bad / "Misplaced.lean").write_text(
        "import FrameBinding\nopen Ghost.Frame\n"
        "example : (layout .payment).order[3]? = some 3 := by decide\n")
    must_reject(bad, "Misplaced.lean", "placing the recipient ahead of the change note")


def check_table(work, current, pinned, name, filename, dependencies):
    dest = work / name
    dest.mkdir()
    for obj in dependencies:
        shutil.copyfile(obj, dest / obj.name)
    for path in (current, pinned):
        equations = path.with_name(filename)
        require(equations.read_bytes() == (HERE / name / filename).read_bytes(),
                f"{filename} changed in {path.parent.name}")
    shutil.copyfile(pinned.with_name(filename), dest / filename)
    run([sys.executable, "-B", HERE / name / "check.py", dest], work)


def main(work, node, library):
    current = rust(work, node, HERE.parent, "current")
    pinned = rust(work, node, library, "pinned")
    require(current.read_bytes() == pinned.read_bytes(), "The two proof libraries disagree")
    shutil.copyfile(pinned, work / pinned.name)
    for name in ("AmountProfiles", "RuleLayout", "FrameLayout"):
        for path in (current, pinned):
            extracted = path.with_name(f"{name}.lean")
            require(extracted.read_bytes() == (HERE / extracted.name).read_bytes(),
                    f"{name} changed in {path.parent.name}")
        shutil.copyfile(extracted, work / extracted.name)
    examples = {"SampleValues", "RuleWitnesses"}
    for name in sorted(examples):
        samples = current.with_name(f"{name}.lean")
        require(samples.read_bytes() == pinned.with_name(samples.name).read_bytes(),
                f"{name} differs between the two proof libraries")
        shutil.copyfile(samples, work / samples.name)
    seen = set()
    for name in MODULES:
        path = work / f"{name}.lean"
        if not path.exists():
            shutil.copyfile(HERE / path.name, path)
        expected = current.with_name(path.name) if name in examples else HERE / path.name
        require(path.read_bytes() == expected.read_bytes(), f"{name} disagrees with the source")
        print(f"Checking {name}", flush=True)
        output = run([*LEAN, "-o", f"{name}.olean", path.name], work, LEAN_PATH=str(work))
        seen.update(check_axioms(output, name))
    require(REQUIRED <= seen, f"Missing kernel results {sorted(REQUIRED - seen)}")
    for name, claim in [
        ("NoCarry", "carryWork 32 4095 1 = 0"),
        ("ConstantCarry", "carryWork 32 0 8 = 8"),
        ("SkipFinal", "carries 32 (2^32 - 1) < 32"),
    ]:
        test = f"{name}.lean"
        (work / test).write_text(
            f"import FrontWork\nopen Ghost.Opening.Frontier\nexample : {claim} := by decide\n")
        must_reject(work, test, claim)
    check_table(work, current, pinned, "rootwire", "RootLayout.lean", work.glob("*.olean"))

    def project_and_check(name, dependencies):
        target = work / name
        run([sys.executable, "-B", HERE / name / "project.py", target], work)
        for obj in dependencies.glob("*.olean"):
            shutil.copyfile(obj, target / obj.name)
        run([sys.executable, "-B", HERE / name / "check.py", target], work)

    project_and_check("holding", work)
    links = work / "links"
    links.mkdir()
    for obj in work.glob("*.olean"):
        shutil.copyfile(obj, links / obj.name)
    run([sys.executable, "-B", HERE / "links/check.py", links], work)
    check_table(work, current, pinned, "gaps", "BorrowRows.lean", links.glob("*.olean"))
    lookup = work / "lookup"
    lookup.mkdir()
    for obj in links.glob("*.olean"):
        shutil.copyfile(obj, lookup / obj.name)
    run([sys.executable, "-B", HERE / "lookup/check.py", lookup], work)
    field = [work / "FieldLaw.olean"]
    arithmetic = [work / (name + ".olean") for name in ("FieldLaw", "RevealEquations", "Conservation")]
    check_table(work, current, pinned, "amounts", "FixedAmounts.lean", arithmetic)
    check_table(work, current, pinned, "bits", "BitEquations.lean", field)
    check_table(work, current, pinned, "hint", "HintEquations.lean", field)
    check_table(work, current, pinned, "expand", "ExpandEquations.lean", (work / "hint").glob("*.olean"))
    check_table(work, current, pinned, "layers", "LayerEquations.lean", [])
    check_table(work, current, pinned, "signed", "SignatureLayout.lean", (work / "layers").glob("*.olean"))
    payment = work / "payment"
    payment.mkdir()
    for source in (work / "rootwire", work / "signed"):
        for obj in source.glob("*.olean"):
            shutil.copyfile(obj, payment / obj.name)
    run([sys.executable, "-B", HERE / "payment/check.py", payment], work)
    project_and_check("display", work)
    project_and_check("claim", work)
    grouped = work / "bundlelink"
    grouped.mkdir()
    for source in (work / "rootwire", work / "layers"):
        for obj in source.glob("*.olean"):
            require(not (grouped / obj.name).exists(), f"Ambiguous module {obj.name}")
            shutil.copyfile(obj, grouped / obj.name)
    run([sys.executable, "-B", HERE / "bundlelink/check.py", grouped], work)
    amount_drift(work)
    rule_drift(work)
    frame_drift(work)
    drift(work)
    fork_drift(work)
    recovery_drift(work)
    decision_drift(work)
    balance_drift(work)
    position_drift(work)
    frontier_drift(work)
    project_and_check("datareturn", work / "rootwire")
    print("Checked the retained-use and accounting theorems against both projections.")


if __name__ == "__main__":
    main(*(Path(x).resolve() for x in sys.argv[1:]))
