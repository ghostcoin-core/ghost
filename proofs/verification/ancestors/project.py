"""Recheck parent recovery and side-chain control flow against the selected node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROUTING = HERE.parent / "routing"
CHAIN = "core/blockchain.go"
PINS = {
    **runpy.run_path(str(ROUTING / "project.py"))["PINS"],
    "triedb/database.go": "78026f53f6f5f50065dc893760f32f5def23a889f0107a451ad64f44e9feac8a",
    "core/state/database.go": "b824c69d162a505367fcfb5185ba498961b81ea3cf7f77f8cfb58e32d9847b57",
}


def compare(path):
    if path.read_bytes() != (HERE / path.name).read_bytes():
        raise SystemExit(f"Review the ancestor projection in {path.name}")


def controls(node, work, extractor, scratch):
    # Scratch copies only. The parser must reject these changes even
    # when the source digest is deliberately left out of the test.
    write, side, single = "writeBlockWithoutState", "insertSideChain", "recoverAncestors"
    unsupported = (
        (write, "bc.insertStopped()", "false"),
        (write, "rawdb.WriteTd(batch, block.Hash()", "rawdb.WriteTd(batch, block.ParentHash()"),
        (write, "rawdb.WriteBlock(batch, block)", "rawdb.WriteBlock(bc.db, block)"),
        (side, "err := consensus.ErrPrunedAncestor", "err := consensus.ErrUnknownAncestor"),
        (side, "errors.Is(err, consensus.ErrPrunedAncestor)", "err == consensus.ErrPrunedAncestor"),
        (side, "canonical.Hash() == block.Hash()", "canonical.Hash() != block.Hash()"),
        (side, "canonical.Root() == block.Root()", "canonical.Root() != block.Root()"),
        (side, "externTd = bc.GetTd(block.Hash()", "externTd = bc.GetTd(block.ParentHash()"),
        (side, "new(big.Int).Add", "new(big.Int).Sub"),
        (side, "!bc.HasBlock(block.Hash()", "bc.HasBlock(block.Hash()"),
        (side, "bc.writeBlockWithoutState(block, externTd)", "bc.writeBlockWithoutState(block, nil)"),
        (side, "ReorgNeeded(current, lastBlock.Header())", "ReorgNeeded(current, it.previous())"),
        (side, "parent := it.previous()", "parent := it.current()"),
        (side, "bc.triedb.Recover(parent.Root)", "bc.triedb.Recover(block.Root())"),
        (side, "numbers = append(numbers, parent.Number.Uint64())",
         "numbers = append(numbers, block.NumberU64())"),
        (side, "parent.Number.Uint64()-1", "parent.Number.Uint64()"),
        (side, "i >= 0; i--", "i > 0; i--"),
        (side, "memory += block.Size()", "memory = block.Size()"),
        (side, "blocks, memory = blocks[:0], 0", "blocks, memory = blocks[:0], memory"),
        (side, "return bc.insertChain(blocks, false, true)", "return bc.insertChain(blocks, false, false)"),
        (single, "bc.stateRecoverable(parent.Root())", "!bc.stateRecoverable(parent.Root())"),
        (single, "parent.ParentHash(), parent.NumberU64()-1", "parent.Hash(), parent.NumberU64()-1"),
        (single, "return common.Hash{}, errInsertionInterrupted", "return common.Hash{}, nil"),
        (single, "if i == 0", "if i == 1"),
        (single, "bc.GetBlock(hashes[i], numbers[i])", "bc.GetBlock(hashes[0], numbers[i])"),
        (single, "return b.ParentHash(), err", "return b.Hash(), err"),
        (single, "return block.Hash(), nil", "return block.ParentHash(), nil"),
    )
    supported = (
        ("height", side, "current.Number.Uint64() >= number", "current.Number.Uint64() > number"),
        ("count", side, "len(blocks) >= 2048", "len(blocks) > 2048"),
        ("bytes", side, "memory > 64*1024*1024", "memory >= 64*1024*1024"),
        ("head", single, "types.Blocks{b}, false, false", "types.Blocks{b}, false, true"),
    )
    target = scratch / CHAIN
    target.parent.mkdir()
    source = (node / CHAIN).read_text()

    def change(method, before, after):
        start = source.index("func (bc *BlockChain) " + method + "(")
        end = source.index("\n}", start)
        if before not in source[start:end]:
            raise SystemExit(f"Review source control {before!r}")
        target.write_text(source[:start] + source[start:].replace(before, after, 1))
        return subprocess.run([extractor, scratch], text=True, capture_output=True, check=False)

    for method, before, after in unsupported:
        result = change(method, before, after)
        if result.returncode != 1 or not result.stderr.startswith("unsupported ancestor AST:"):
            raise SystemExit(f"Expected rejection of {after!r}.\n{result.stderr}")
    for key, method, before, after in supported:
        result = change(method, before, after)
        result.check_returncode()
        dest = work / key / "AncestorLayout.lean"
        dest.parent.mkdir(exist_ok=True)
        dest.write_text(result.stdout)
    print(f"Rejected {len(unsupported)} source changes and translated {len(supported)} controls.")


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the ancestor walk mapping for {name}")
    work.mkdir(parents=True, exist_ok=True)
    routing = work.parent / "routing"
    if not (routing / "fixture_test.go").is_file():
        raise SystemExit("Run the sibling routing projector and checker before ancestors")
    fixture = work / "fixture_test.go"
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        scratch = Path(tmp)
        extractor = scratch / "extract"
        subprocess.run(["go", "build", "-o", extractor, HERE / "project.go"], check=True,
                       env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
        layout = work / "AncestorLayout.lean"
        with layout.open("wb") as out:
            subprocess.run([extractor, node, fixture], stdout=out, check=True)
        compare(layout)
        controls(node, work, extractor, scratch)

    # The routing package supplies the same in-memory chain and fake
    # header verifier used for the direct helper checks.
    files = {
        node / "core/routing_record_test.go": ROUTING / "record_test.go",
        node / "core/routing_fixture_test.go": routing / "fixture_test.go",
        node / "core/ancestor_record_test.go": HERE / "record_test.go",
        node / "core/ancestor_fixture_test.go": fixture,
    }
    if any(p.exists() for p in files):
        raise SystemExit("An ancestor overlay destination already exists")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(p): str(src) for p, src in files.items()}}))
    rows = work / "AncestorRows.lean"
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-timeout=2m", "-overlay", overlay, "-v",
        "-run", "^TestAncestor(Record|Segments|Direct)$", "./core",
    ], cwd=node, env={**os.environ, "GHOST_ANCESTOR_ROWS": str(rows)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for name in ("Record", "Segments", "Direct"):
        if result.stdout.count(f"--- PASS: TestAncestor{name} (") != 1:
            raise SystemExit(f"Expected one TestAncestor{name} pass")
    compare(rows)


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
