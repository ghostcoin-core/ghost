"""Check processor proofs, observations, and negative controls in the Lean kernel."""

from pathlib import Path
import os
import re
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
bridge = runpy.run_path(str(HERE.parent / "check-openings.py"))
require, run, lean = bridge["require"], bridge["run"], bridge["LEAN"]
GATE = ("TxGateLayout", "TypeGate")
MODULES = (
    "ProcessorSpec ProcessorLayout ProcessorStep ProcessorRun ProcessorPairing ProcessorBindings ProcessorOutcome "
    "ProcessorFixtures ProcessorRows ProcessorCases"
).split()
REQUIRED = {"Ghost.Processor." + name for name in (
    "dispatchExact planAvailable planFlags contextGuard invocationGuard invokedRoute "
    "stepExact stepPasses appendExact completeIff finalizedOnce passesCons successIff "
    "successGuards collectCons loopSuccess successOutput receiptCount failureOutput "
    "firstError failurePrefix scanExact noRootInBindings installExact consumeExact "
    "storeInitial storeShape storeInstallExact storeConsumeExact storeReadyExact storeStepExact "
    "storeStepValid storeStepRefines storeLoopExact storeProcessExact storeProcessIff "
    "pairedRoot loadedIff emptyIff processIff preserveCount alignedFinish finishCountExact "
    "withdrawalBoundary withdrawalsLast transactionFailureIff observationsMatch everyRouteInOrder"
).split()}


def negative_controls(work):
    bad = work / "negative"
    bad.mkdir(exist_ok=True)
    for module in (*GATE, *MODULES):
        shutil.copyfile(work / f"{module}.olean", bad / f"{module}.olean")
    claims = (
        ("an unsupported type reaching the account fallback",
         "(nodePlan 0x58).isSome = true"),
        ("a bundle without a chain reaching the handler",
         "(process {chain := false} [{kind := 0x55}]).handlers = [.bundle]"),
        ("a policy action routed as a reveal",
         "(process {} [{kind := 0x54}]).handlers = [.reveal]"),
        ("failed conversion setting an account context",
         "(process {} [{kind := 0x52, messageOK := false}]).contexts = [0]"),
        ("returning receipts in reverse order",
         "(process {} [{kind := 0x50, receipt := 1}, {kind := 0x51, receipt := 2}]).out.receipts = [2, 1]"),
        ("dropping an entry from an ordinary receipt",
         "(process {} [{kind := 0x53, logs := [4, 5]}]).out.logs = [4]"),
        ("copying the root's log list into the block logs",
         "(process {} [{kind := 0x56, claimed := [1], logs := [2]}, "
         "{kind := 0x57, atRoot := 1, current := 1}]).out.logs = [2]"),
        ("a later check after the first error",
         "(process {} [{kind := 0x51, handlerOK := false}, {kind := 0x52}]).checks = [0, 1]"),
        ("publishing partial gas usage after an error",
         "(process {} [{kind := 0x52, gasAfter := 7}, {kind := 0}]).out.gas = 7"),
        ("installing an empty binding list", "(nodeStoreInstall ⟨none, 0⟩ [] []).isSome = true"),
        ("replacing an exhausted root", "(nodeStoreInstall ⟨some [1], 1⟩ "
         "[{kind := 0x57, atRoot := 2}] [2]).isSome = true"),
        ("consuming a binding with no root", "(nodeStoreConsume ⟨none, 0⟩ 0).isSome = true"),
        ("skipping the next binding", "nodeStoreConsume ⟨some [1, 2], 0⟩ 1 = some ⟨some [1, 2], 2⟩"),
        ("completing an unfinished store", "nodeStoreReady ⟨some [1], 0⟩ = true"),
        ("a binding before its root", "(process {} [{kind := 0x57}]).failure = none"),
        ("a second root passing the suffix scan",
         "(invoked {} {kind := 0x56} [{kind := 0x56}]).isSome = true"),
        ("a binding that changed since the root scan",
         "(process {} [{kind := 0x56, claimed := [3]}, "
         "{kind := 0x57, atRoot := 3, current := 2}]).failure = none"),
        ("an unfinished root reaching finalization",
         "(loop {} (.loaded [3] 0) 0 {} []).finalized = 1"),
        ("a premature withdrawal reaching finalization",
         "(process {withdrawals := 1} []).finalized = 1"),
        ("finalizing an empty block twice", "(process {} []).finalized = 2"),
    )
    # Batch the controls, but require a false proposition diagnostic on
    # every expected line. A missing import or unrelated error cannot pass.
    test = bad / "Refuse.lean"
    test.write_text("import ProcessorCases\nimport ProcessorBindings\nopen Ghost.Processor\n" + "".join(
        f"example : {statement} := by decide\n" for _, statement in claims))
    result = subprocess.run([*lean, test.name], cwd=bad, env={**os.environ, "LEAN_PATH": str(bad)},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False)
    lines = re.findall(r"^Refuse\.lean:(\d+):\d+: error: Tactic `decide` proved that the proposition$",
                       result.stdout, re.M)
    require(result.returncode == 1 and result.stdout.count("\nis false\n") == len(claims)
            and result.stdout.count(": error:") == len(claims),
            "Expected only false proposition diagnostics.\n" + result.stdout)
    for i, (reason, _) in enumerate(claims, start=4):
        require(str(i) in lines, f"Expected the kernel to reject {reason}.\n" + result.stdout)
    print(f"The kernel rejected {len(claims)} false statements.")


def source_drift(work):
    changed = work / "changed"
    layout = "ProcessorLayout.lean"
    src = (HERE / layout).read_text()
    altered = src.replace(".publicRoot, .chainAndScan, false", ".publicRoot, .chainAndScan, true")
    require(src != altered and (changed / layout).read_text() == altered,
            "The changed public-root log route must come from the Go source control")
    for name in (*GATE, "ProcessorSpec"):
        shutil.copyfile(work / f"{name}.olean", changed / f"{name}.olean")
    run([*lean, "-o", "ProcessorLayout.olean", layout], changed, LEAN_PATH=str(changed))
    shutil.copyfile(HERE / "ProcessorStep.lean", changed / "ProcessorStep.lean")
    result = subprocess.run([*lean, "ProcessorStep.lean"], cwd=changed,
                            env={**os.environ, "LEAN_PATH": str(changed)},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False)
    require(result.returncode == 1 and "Tactic `rfl` failed" in result.stdout
            and "publicRoot" in result.stdout,
            "The dispatch proof must reject a change to root log handling.\n" + result.stdout)
    print("The dispatch proof rejected the changed Go log branch.")


def main(work):
    seen = set()
    for name in (*GATE, *MODULES):
        path = work / f"{name}.lean"
        src = (HERE.parent / "txgate" if name in GATE else HERE) / path.name
        if name in {"TxGateLayout", "ProcessorLayout", "ProcessorRows"}:
            require(path.is_file() and path.read_bytes() == src.read_bytes(),
                    f"Run project.py to regenerate {path.name} from the selected node")
        else:
            shutil.copyfile(src, path)
        output = run([*lean, "-o", f"{name}.olean", path.name], work, LEAN_PATH=str(work))
        printed = bridge["check_axioms"](output, name)
        if name in MODULES:
            seen.update(printed)
    require(REQUIRED == seen, f"Changed processor kernel results {sorted(REQUIRED ^ seen)}")
    negative_controls(work)
    source_drift(work)
    print(f"Checked {len(seen)} block processor results.")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
