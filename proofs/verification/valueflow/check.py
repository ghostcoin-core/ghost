"""Replay the combined posting proofs and refute changed source programs."""

import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = bridge["require"]
totals = runpy.run_path(str(HERE.parent / "totalwords/check.py"))
journal = runpy.run_path(str(HERE.parent / "accountjournal/check.py"))
compile_module = totals["compile_module"]
MODULES = [
    "Value" + s for s in (
        "Machine Routes Projection Writes Ordinary Policy Moves Branch Equation Gas Call "
        "Block Chain Readback Scope Balances Support Split Journal Agreements Trace Observed "
        "Cases Example Retained"
    ).split()
]
GENERATED = {"ValueRoutes", "ValueObserved"}
REQUIRED = {"Ghost.ValueFlow." + name for name in (
    "accountFrame accountsComplete actualOrders actualReceipt actualTrace admitted afterFailure "
    "allActions allAdmitted allBranches allPosted allPostings allPrograms anyCover append "
    "batchCovered beforeFinish blockCovered blockExecution bothCommits bothPayments branch "
    "branchDifference branchLedger branchRun buyPost chainCovered chainHeight cleanup "
    "closePosted code coinDeposit coinPayment compiledChain countersCovered coverageIndependent "
    "coveredAppend dataDeposit dataPayment depositCovered distribution dropOnFailure dropPrefix "
    "emptyMatches everyAccount everyTotal exactPrefix exactRun exactSupply exactWrite "
    "expectedLoss extendTrace extended feeFrame feePost feePosted fields finalValue "
    "frameExecution fromGenesis fromTestGenesis funded gasOrder gasPurchase gasRefund "
    "genesisRead hiddenWords incoming initialReward inspectCounters invariant keepAll keySet "
    "lastCredit lastRead lower lowerAll minus mixedPost modeledIff moneyAppend netIncome "
    "nextAmount noOtherFunds noRetainedCall onePosting onlyCountersFail openingPost "
    "operationCovered outerRollback outgoing outsideCounts payPosted persists plain plainCall "
    "plainTransfer plus plusLimit plusZero policyCharge policyClose policyDebit policyOpen "
    "policyPay policyRecommit postedCovered postedTrace posting prefixRun preserveBlock program "
    "programCovered programs publicBlock readAt readStock readTotals readback refundPost "
    "replacePosted replacement reservePosting restored resumed retainedAgreement retainedBlock "
    "returned revealPosting revertIndex rewardSafe sameIssuance sampleSize savedEntries "
    "selfPost sendPost separate sequence singleAccount singlePost singleTotal singleton "
    "slotPost splitAt storedAppend subsidy supplyFromWrites testLimit testRun totalSupply "
    "totalsFrame traceEquiv traceExecution traceInputs twoCredits uninterrupted uniqueView "
    "visible written"
).split()}


def dependencies(work):
    # In the integrated check both parent suites have just been built
    # in this run. Verify the relevant parent sources before object reuse.
    parents = (("totalwords", totals, "TotalSupply"), ("accountjournal", journal, "AccountFees"))
    if all((work.parent / directory).is_dir() for directory, _, _ in parents):
        for directory, package, last in parents:
            previous = work.parent / directory
            for module in package["MODULES"]:
                source = module + ".lean"
                require((previous / source).read_bytes() ==
                        (HERE.parent / directory / source).read_bytes(), "Changed dependency " + source)
                if module == last:
                    break
            for obj in previous.glob("*.olean"):
                if directory == "accountjournal" or obj.stem.startswith("Total"):
                    shutil.copyfile(obj, work / obj.name)
        return

    # Standalone mode builds a fresh ledger, supply and journal.
    totals["supply"](work)
    journal["dependencies"](work)
    for directory, package, last in parents:
        for module in package["MODULES"]:
            source = HERE.parent / directory / (module + ".lean")
            shutil.copyfile(source, work / source.name)
            compile_module(work, module)
            if module == last:
                break
    for name in ("RetainedRows", "GenesisSupply"):
        source = HERE.parent / "chain" / (name + ".lean")
        shutil.copyfile(source, work / source.name)
        compile_module(work, name)


SEED = """import ValueRetained
open Ghost Ghost.ValueFlow
open Ghost.TotalWords (words)
open Ghost.Opening (Holder)
def offer : GasFees.Offer := ⟨100,10,3,2,7⟩
def usage : GasFees.Usage := ⟨20,0⟩
def debit : List Op := [.sub payer 1]
def possible (b : View) (ops : List Op) := (inspect b ops).isSome
def result (ops : List Op) := (inspect (observe empty) ops).map sample
"""


def examples(work, preamble, claims):
    first = preamble.count("\n") + 2
    path = work / "Rejected.lean"
    path.write_text(preamble + "\n" + "".join(f"example : {claim} := by decide\n" for claim in claims))
    result = subprocess.run([*bridge["LEAN"], path.name], cwd=work, text=True,
                            env={**os.environ, "LEAN_PATH": str(work)}, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    errors = re.findall(r"^Rejected\.lean:(\d+):\d+: error: Tactic .decide. proved", result.stdout, re.M)
    require(result.returncode == 1 and result.stdout.count(": error") ==
            result.stdout.count("\nis false\n") == len(claims)
            and list(map(int, errors)) == list(range(first, first + len(claims))),
            "Expected only rejected equalities.\n" + result.stdout)


def drift(work):
    changed = runpy.run_path(str(HERE / "project.py"))["CHANGED"]
    claims = []
    for i, (_, _, _, case) in enumerate(changed):
        _, args = case.split(" ", 1)
        claims.append(f"node{case} = variant{i} {args}")
    # A changed route may discard a parameter, for instance the tip.
    # Name only discarded parameters with a leading underscore.
    definitions = []
    for variant in (work / "alternatives.txt").read_text().split("\n\n"):
        header, body = variant.split("\n", 1)
        for arg in re.findall(r"\(([^:]+) :", header):
            for name in arg.split():
                if not re.search(rf"\b{name}\b", body):
                    header = re.sub(rf"\b{name}\b", "_" + name, header)
        definitions.append(header + "\n" + body)
    examples(work, SEED + "\n\n".join(definitions), claims)
    print(f"Refuted {len(claims)} changed Go routes.")


def controls(work):
    claims = [
        "possible (observe empty) debit = true",
        "possible (observe empty) [.add payer (2^256)] = true",
        "possible (observe empty) [.add payer (2^256 - 1),.add payer 1] = true",
        "possible (observe empty) [.add miner 1,.sub payer 1] = true",
        "possible (observe empty) (nodePay payee 1) = true",
        "possible (observe empty) (nodeRecommit 1) = true",
        "possible (observe empty) (nodeAction miner 1 1) = true",
        "possible (observe empty) (nodeClose 1) = true",
        "possible (observe empty) (nodeDataIn payer) = true",
        "possible (observe empty) (nodePurchase payer offer) = true",
        "possible (view one) (nodeCoinIn payer (one.accounts payer + 1)) = true",
        "possible (view four) (nodeClose 516) = true",
        "possible (view closed) (nodePay miner 1) = true",
        "possible (view three) (nodeRecommit 801) = true",
        "possible (view three) (nodePay payee 800 ++ nodeAction miner 1 1) = true",
        "possible (view three) (nodePay payee 801 ++ nodeRecommit 1) = true",
        "possible ⟨one.accounts,⟨2^256 - 1,0,0⟩⟩ (nodeCoinIn payer 1) = true",
        "possible ⟨one.accounts,⟨0,2^256 - 1,0⟩⟩ (nodeCoinOut miner payee 1 0 0) = true",
        "result (nodeReward .fast 1 miner) = result (nodeReward .fast 2 miner)",
        "result (nodeReward .fast 1 payer) = result (nodeReward .fast 1 payee)",
        "result (nodeCoinOut miner miner 90 10 3) = result (nodeCoinOut miner miner 90 10 0)",
        "result (nodeDataOut miner 3) = result (nodePolicyFee miner 3 3)",
        "result (nodeRefund payer miner offer usage) = result (nodeRefund miner payer offer usage)",
        "nodeCoinIn payer 1000 = (nodeCoinIn payer 1000).reverse",
        "nodeOpen 1 = (nodeOpen 1).reverse",
        "nodeRecommit 7 = (nodeRecommit 7).reverse",
        "nodeAction miner 10 3 = nodeAction miner 10 10",
        "nodePay miner 10 = nodeTransfer payer miner 10",
        "nodeDataIn payer = nodeCoinIn payer 1000",
        "nodePurchase payer offer = [.sub payer 1000]",
        "nodeRefund payer miner offer usage = [.add payer 100,.add miner 0]",
        "moneyOps (nodeOpen 800) ≠ []",
        "storedOps (nodeTransfer payer miner 7) ≠ []",
        "kept [(false,debit)] = debit",
        "kept [(true,debit)] = []",
        "observedWrites[1]?.map Record.retained = observedWrites[1]?.map Record.staged",
        "observedWrites[4]?.map Record.retained = observedWrites[4]?.map Record.staged",
        "observedWrites[9]?.map Record.retained = observedWrites[9]?.map Record.staged",
        "observedWrites[14]?.map Record.retained = observedWrites[14]?.map Record.staged",
        "observedWrites[16]?.map Record.retained = some (sample (view four))",
        "firstOut.retired = 10",
        "nextOut.retired = 7",
        "feeState.retired = 14",
        "five.retired = 21",
        "five.pool.held = 515",
        "five.pool.outgoing = 800",
        "five.pool.incoming = Opening.nodeReserve + 1000",
        "five.accounts miner = three.accounts miner",
    ]
    examples(work, SEED, claims)
    print(f"Refuted {len(claims)} incorrect posting, balance and rollback claims.")


def main(work):
    require(work != HERE and not list(work.glob("*.olean")), "Use a fresh value directory")
    require({p.stem for p in HERE.glob("*.lean")} == set(MODULES), "Review value modules")
    dependencies(work)
    seen = set()
    for name in MODULES:
        path = work / (name + ".lean")
        source = HERE / path.name
        if name not in GENERATED:
            shutil.copyfile(source, path)
        require(path.read_bytes() == source.read_bytes(), "Changed value projection " + name)
        seen.update(compile_module(work, name))
    require(seen == REQUIRED, f"Review posted value results {sorted(seen ^ REQUIRED)}")
    drift(work)
    controls(work)
    print(f"Checked {len(seen)} combined value results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
