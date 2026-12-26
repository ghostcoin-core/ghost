"""Check source pins and Go iteration control flow, then record the selected node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ITERATOR = "core/blockchain_insert.go"
CHAIN = "core/blockchain.go"
WORKERS = "core/sender_cacher.go"
PINS = {
    ITERATOR: "3ec0c43b0655a8c90beb3f89184dcc40801dabf5f1461eec30aaf938c37c5681",
    CHAIN: "4bc72e1ca822e66aaa32751521d91be3426e6808adc24c0d7f0b81e763e8ebd1",
    WORKERS: "ef22a3d2b78c3c0a8323c18d0ee4961c3ae013b1eb701abde6dfeb8601dcdf35",
    "core/types.go": "de5d9bdc373d941862da16893783f077fdf82f38497e059e2604fce41bea973c",
    "core/types/block.go": "c0c0326354344fa22d6b691b1f29b4d8ca2513c48ddd51f896f57cdcdaa2189e",
    "core/types/tx_ghost_account.go": "4a708a70db2062081d11f96f961d9cca670131ebfd5d953b7cb950ccaae3e099",
    "core/types/transaction_signing.go": "c26e8c95378ad20165ac69fc6adb856b61eaaede3db5e8e0f7d3a53260e25154",
}


def compare(path):
    if path.read_bytes() != (HERE / path.name).read_bytes():
        raise SystemExit(f"Review the changed iteration projection in {path.name}")


def controls(node, work, extractor):
    # These are scratch copies, never compiled as a node. The AST checks
    # must catch changes even after source digests have been reviewed.
    unsupported = (
        (ITERATOR, "index:     -1,", "index:     0,"),
        (ITERATOR, "return len(it.chain) - it.index", "return len(it.chain) - it.index - 1"),
        (ITERATOR, "return it.index + 1", "return it.index"),
        (ITERATOR, "it.index++", "it.index--"),
        (ITERATOR, "it.index = len(it.chain)", "it.index = len(it.chain) - 1"),
        (ITERATOR, "it.errors, <-it.results", "it.errors, nil"),
        (ITERATOR, "it.errors[it.index] != nil", "it.errors[it.index] == nil"),
        (ITERATOR, "len(it.errors) <= it.index+1", "len(it.errors) <= it.index"),
        (ITERATOR, "return it.chain[it.index+1], nil",
         "return it.chain[it.index+1], it.validator.ValidateBody(it.chain[it.index+1])"),
        (ITERATOR, "it.index < 1", "it.index < 2"),
        (ITERATOR, "return it.chain[it.index].Header()", "return it.chain[0].Header()"),
        (ITERATOR, "return it.chain[0]", "return it.chain[1]"),
        (CHAIN, "make(chan error, len(chain))", "make(chan error)"),
        (CHAIN, "newInsertIterator(chain, verified,", "newInsertIterator(chain, results,"),
        (CHAIN, "if err == nil && len(block.Transactions())", "if err != nil && len(block.Transactions())"),
        (CHAIN, "block.Number(), block.Time()), genesis)", "block.Number(), 0), genesis)"),
        (CHAIN, "out <- err\n\t\t}", "out <- nil\n\t\t}"),
        (CHAIN, "close(stop)\n\t\t<-done", "<-done\n\t\tclose(stop)"),
        (WORKERS, "inc:    tasks,", "inc:    1,"),
        (WORKERS, "task.txs[i]", "task.txs[0]"),
    )
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        scratch = Path(tmp)
        (scratch / "core").mkdir()
        for name in (CHAIN, ITERATOR, WORKERS):
            shutil.copyfile(node / name, scratch / name)

        def change(path, old, new):
            src = (node / path).read_text()
            if old not in src:
                raise SystemExit(f"Review the source control for {old!r}")
            (scratch / path).write_text(src.replace(old, new, 1))
            result = subprocess.run([extractor, scratch], capture_output=True, text=True, check=False)
            (scratch / path).write_text(src)
            return result

        for path, old, new in unsupported:
            result = change(path, old, new)
            if result.returncode != 1 or not result.stderr.startswith("unsupported iteration AST:"):
                raise SystemExit(f"Expected rejection of {new!r}: {result.stderr}")
        changed = change(CHAIN, "err == nil && len(block.Transactions()) > 0",
                         "err == nil && len(block.Transactions()) >= 0")
        changed.check_returncode()
        if "err.isNone && decide (txs ≥ 0)" not in changed.stdout:
            raise SystemExit("Projection missed the changed sender recovery gate")
        dest = work / "changed" / "IterationLayout.lean"
        dest.parent.mkdir(exist_ok=True)
        dest.write_text(changed.stdout)
    print(f"Detected {len(unsupported) + 1} changes to iterator and sender scheduling sources.")


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the iteration mapping for {name}")
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as temp:
        extractor = Path(temp) / "extract"
        subprocess.run(["go", "build", "-o", extractor, HERE / "project.go"], check=True,
                       env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
        layout = work / "IterationLayout.lean"
        with layout.open("wb") as out:
            subprocess.run([extractor, node], stdout=out, check=True)
        compare(layout)
        controls(node, work, extractor)
    dst = node / "core/iteration_record_test.go"
    if dst.exists():
        raise SystemExit("Iterator overlay target already exists")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(dst): str(HERE / "record_test.go")}}))
    rows = work / "IterationRows.lean"
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-timeout=2m", "-overlay", overlay, "-v",
        "-run", "^TestIteration(Exhaustive|Record|Workers)$", "./core",
    ], cwd=node, env={**os.environ, "GHOST_ITERATION_ROWS": str(rows)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for test in ("TestIterationExhaustive", "TestIterationRecord", "TestIterationWorkers"):
        if result.stdout.count(f"--- PASS: {test} (") != 1:
            raise SystemExit(f"Expected exactly one pass for {test}")
    compare(rows)


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
