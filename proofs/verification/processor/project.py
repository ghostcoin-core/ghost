"""Project block processing, test source drift, and record the selected node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
GATE = HERE.parent / "txgate"
PROCESSOR = "core/state_processor.go"
PUBLIC = "core/ghostpriv/publicroot.go"
BINDING = "core/types/tx_ghost_public_root.go"
COPY = "common/bytes.go"

# Reuse txgate's projection and pins, including StateProcessor.Process,
# CheckTxType, IsGhostReveal, the typed transactions and public-root logic.
PINS = {
    COPY: "c537238baf74dc4a2953d8f5c8a5b3e9add255cddc6da1cc660aac309e1f7f7e",
    **runpy.run_path(str(GATE / "project.py"))["PINS"],
    "core/ghost_account_tx_test.go": "b50731e38885d0848e823d750fab3badfe5e5810cb2173cea415345f342401e0",
    "core/ghostpriv/verifier.go": "8001dd0d0715bbcad20b95824795f8dce8668a1debb178ad7a9624492a202c97",
    "core/ghostpriv/ghostprivtest/publicroot.go": "66b855a7a0c3f9bce0e4fdc63d43035dd9576192adb37c5148428fe61edab86d",
    "core/ghostpriv/ghostprivtest/ghostprivtest.go": "e0ce13947b08bd4df1cac33ce600b2b2fdc9c276e53c30f3cf27e552e2f19747",
    "core/policy_action.go": "87d95adc01702ff17a541ec43287cf3a0fd976aaa2ec2665911306375e4dc154",
}


def compare(path, src=HERE):
    if path.read_bytes() != (src / path.name).read_bytes():
        raise SystemExit(f"Review the changed processor projection in {path.name}")


def source_controls(node, work, extractor):
    """Exercise the extractor on scratch copies after the pin checks."""
    no_match = (
        (PROCESSOR, "err := types.CheckTxType(tx)", "err := types.CheckTxType(nil)"),
        (PROCESSOR, "if p.bc == nil {", "if p.bc != nil {"),
        (PROCESSOR, "SetTxContext(tx.Hash(), i)", "SetTxContext(tx.Hash(), i + 1)"),
        (PROCESSOR, "Transactions()[i+1:]", "Transactions()[i:]"),
        (PROCESSOR, "return nil, nil, 0,", "return receipts, allLogs, *usedGas,"),
        (PROCESSOR, "append(receipts, receipt)", "append(receipts, receipts...)"),
        (PROCESSOR, "roots.next++", "roots.next--"),
        (PROCESSOR, "roots.bindings = verified", "roots.bindings = bindings"),
        (PROCESSOR, "roots.bindings == nil", "len(roots.bindings) == 0"),
        (PROCESSOR, "roots.bindings != nil", "roots.bindings == nil"),
        (PUBLIC, "return r.Bindings, nil", "return bindings, nil"),
        (PUBLIC, "p[offRootProof:offRootBindings:offRootBindings]", "p[offRootProof:offRootBindings]"),
        (PUBLIC, "if n < 1 {", "if n < 0 {"),
        (PUBLIC, "proof = common.CopyBytes(proof)", "proof = proof"),
        (PUBLIC, "r.Proof = common.CopyBytes(r.Proof)", "r.Proof = r.Proof"),
        (PUBLIC, "bindings, transferRootProof)", "bindings, copyRootProof)"),
        (PUBLIC, "bindings, copyRootProof)", "bindings, transferRootProof)"),
        (PUBLIC, "transferRootProof = true", "transferRootProof = false"),
        (BINDING, "return append([]byte{GhostPublicRootTxType}, inner.Payload...)",
         "return inner.Payload"),
        (COPY, "copy(copiedBytes, b)", "copy(copiedBytes, b[1:])"),
        (PROCESSOR, "node != roots.bindings[roots.next]", "node != roots.bindings[0]"),
        (PROCESSOR, "r.next != len(r.bindings)", "r.next > len(r.bindings)"),
        (PROCESSOR, "p.engine.Finalize(", "p.engine.SkipFinalize("),
        (PUBLIC, "r.Bindings[i] != bindings[i]", "r.Bindings[i] != bindings[0]"),
    )
    changed = (
        ("tx.Type() == types.GhostBundleTxType", "tx.Type() == types.GhostBindingTxType",
         "t == nodeGhostBindingTxType then some ⟨.bundle"),
        ("blockTime) || p.config", "blockTime) && p.config", "b.byTime && b.byHeight"),
        ("append(receipts, receipt)\n\t\t\tcontinue",
         "append(receipts, receipt)\n\t\t\tallLogs = append(allLogs, receipt.Logs...)\n\t\t\tcontinue",
         "some ⟨.publicRoot, .chainAndScan, true⟩"),
    )
    with tempfile.TemporaryDirectory(dir=work) as temp:
        scratch = Path(temp)
        for rel in (PROCESSOR, PUBLIC, BINDING, COPY):
            (scratch / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(node / rel, scratch / rel)

        def mutate(rel, old, new):
            src = (node / rel).read_text()
            if old not in src:
                raise SystemExit(f"Review source control for {old!r}")
            (scratch / rel).write_text(src.replace(old, new, 1))
            result = subprocess.run([extractor, scratch], capture_output=True, text=True, check=False)
            (scratch / rel).write_text(src)
            return result

        for rel, old, new in no_match:
            result = mutate(rel, old, new)
            if result.returncode != 1 or not result.stderr.startswith("unsupported processor AST:"):
                raise SystemExit(f"Did not reject {new!r}: {result.stderr}")
        for old, new, expected in changed:
            result = mutate(PROCESSOR, old, new)
            result.check_returncode()
            if expected not in result.stdout or result.stdout == (HERE / "ProcessorLayout.lean").read_text():
                raise SystemExit(f"Projection missed {new!r}")
            if ".publicRoot" in expected:
                # Rebuild the actual proofs against this changed Go projection.
                dest = work / "changed" / "ProcessorLayout.lean"
                dest.parent.mkdir(exist_ok=True)
                dest.write_text(result.stdout)
    print(f"Detected {len(no_match) + len(changed)} processor source changes.")


def project(node, work):
    if not {PROCESSOR, PUBLIC, BINDING, COPY} <= PINS.keys():
        raise SystemExit("Missing source pin for the processor AST")
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the processor mapping for {name}")
    work.mkdir(parents=True, exist_ok=True)
    env = {**os.environ, "GO111MODULE": "off", "GOPROXY": "off"}
    txgate = work / "TxGateLayout.lean"
    with txgate.open("wb") as out:
        subprocess.run(["go", "run", GATE / "project.go", node], env=env, stdout=out, check=True)
    compare(txgate, GATE)
    layout = work / "ProcessorLayout.lean"
    with tempfile.TemporaryDirectory(dir=work) as temp:
        extractor = Path(temp) / "extract"
        subprocess.run(["go", "build", "-o", extractor, HERE / "project.go"], env=env, check=True)
        with layout.open("wb") as out:
            subprocess.run([extractor, node], stdout=out, check=True)
        compare(layout)
        source_controls(node, work, extractor)

    dst = node / "core/processor_record_test.go"
    if dst.exists():
        raise SystemExit("Processor overlay target already exists")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(dst): str(HERE / "record_test.go")}}))
    rows = work / "ProcessorRows.lean"
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-overlay", overlay, "-v",
        "-run", "^TestProcessorRecord$", "./core",
    ], cwd=node, env={**os.environ, "GHOST_PROCESSOR_ROWS": str(rows)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestProcessorRecord (") != 1:
        raise SystemExit("Expected exactly one processor recording test")
    compare(rows)


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
