"""Regenerate and test the import routing projection against the selected node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CHAIN = "core/blockchain.go"
PINS = {
    CHAIN: "4bc72e1ca822e66aaa32751521d91be3426e6808adc24c0d7f0b81e763e8ebd1",
    "core/blockchain_insert.go": "3ec0c43b0655a8c90beb3f89184dcc40801dabf5f1461eec30aaf938c37c5681",
    "core/error.go": "f20849a3221516dd55237824c0ca3e072ff7f7af49e05d21a0464fedecebba70",
    "consensus/errors.go": "5ce4872a10c80442e2c8c56d51257cf609573f97d72186d36072ab46c1b9c42b",
    "core/blockchain_reader.go": "7f6725b691b6bebd0851731cf3e2f41d4b7e42357999270f41652d35436cfc6e",
    "core/forkchoice.go": "86093f8c6592b84dea6600749ae8f1747491e6e3e140563b04f600ae90c65d3d",
    "core/headerchain.go": "51dc839b642f286e9f42617a8bea7f8cb326a475cf9248a12e0b0b716831c9d3",
    "core/state/snapshot/snapshot.go": "627509425f93c6b4519b8be09868d0f78752b57ffc6cec92c4d7e06f51f5699b",
    "core/types/block.go": "c0c0326354344fa22d6b691b1f29b4d8ca2513c48ddd51f896f57cdcdaa2189e",
    "core/rawdb/accessors_chain.go": "28faf7c12e687ca73e1f9f4da9561fbfb4c53b0dd85a954420fb29021d7a7e01",
}


def compare(path):
    if path.read_bytes() != (HERE / path.name).read_bytes():
        raise SystemExit(f"Review the routing projection in {path.name}")


def controls(node, work, extractor, scratch):
    # Change only a temporary source copy. Unsupported changes must fail
    # in the AST checker even without the digest guard.
    unsupported = (
        ("!errors.Is(err, ErrKnownBlock)", "err != ErrKnownBlock"),
        ("bc.snaps.Snapshot(header.Root) != nil", "bc.snaps.Snapshot(header.Root) == nil"),
        ("parent := it.previous(); parent != nil", "parent := it.current(); parent != nil"),
        ("bc.GetHeaderByHash(header.ParentHash)", "bc.GetHeaderByHash(header.Hash())"),
        ("parentRoot == (common.Hash{})", "parentRoot != (common.Hash{})"),
        ("bc.snaps.Snapshot(parentRoot) == nil", "bc.snaps.Snapshot(parentRoot) != nil"),
        ("reorg, err = bc.forker.ReorgNeeded(current, block.Header())",
         "reorg, _ = bc.forker.ReorgNeeded(current, block.Header())"),
        ("bc.GetCanonicalHash(block.NumberU64()) != block.Hash()",
         "bc.GetCanonicalHash(block.NumberU64()) == block.Hash()"),
        ("bc.writeKnownBlockAsHead(block);", "bc.writeKnownBlockAsHead(it.first());"),
        ("return bc.insertSideChain(block, it)", "return bc.insertSideChain(it.first(), it)"),
        ("_, err := bc.recoverAncestors(block)", "_, err := bc.recoverAncestors(it.first())"),
        ("bc.futureBlocks.Contains(it.first().ParentHash())", "bc.futureBlocks.Contains(block.ParentHash())"),
        ("stats.queued += it.processed()", "stats.queued += it.remaining()"),
        ("stats.ignored += len(it.chain)", "stats.ignored += it.index"),
        ("bc.futureBlocks.Remove(block.Hash())\n\t\tstats.ignored", "stats.ignored"),
        ("bc.reportBlock(block, nil, err)", "bc.reportBlock(block, nil, nil)"),
        ("stats.queued++", "stats.ignored++"),
        ("block.Difficulty().Cmp(common.Big0) == 0", "block.Difficulty().Cmp(common.Big0) != 0"),
        ("bc.futureBlocks.Add(block.Hash(), block)", "bc.futureBlocks.Add(block.ParentHash(), block)"),
    )
    supported = (
        ("deadline", "block.Time() > max", "block.Time() >= max"),
        ("leading", "it.index == 0 || errors.Is(err, consensus.ErrUnknownAncestor)",
         "it.index == 0 && errors.Is(err, consensus.ErrUnknownAncestor)"),
        ("pruned", "case errors.Is(err, consensus.ErrPrunedAncestor):",
         "case errors.Is(err, consensus.ErrFutureBlock):"),
    )
    source = (node / CHAIN).read_text()
    target = scratch / CHAIN
    target.parent.mkdir()
    # Exclude unrelated code earlier in blockchain.go using the parsed
    # functions' source region. The extractor still reads the entire file.
    start = source.index("func (bc *BlockChain) addFutureBlock(")

    def change(old, new):
        if old not in source[start:]:
            raise SystemExit(f"Review source control {old!r}")
        target.write_text(source[:start] + source[start:].replace(old, new, 1))
        return subprocess.run([extractor, scratch], text=True, capture_output=True, check=False)

    for old, new in unsupported:
        result = change(old, new)
        if result.returncode != 1 or not result.stderr.startswith("unsupported routing AST:"):
            raise SystemExit(f"Expected rejection of {new!r}.\n{result.stderr}")
    for key, old, new in supported:
        result = change(old, new)
        result.check_returncode()
        dest = work / key / "RoutingLayout.lean"
        dest.parent.mkdir(exist_ok=True)
        dest.write_text(result.stdout)
    print(f"Rejected {len(unsupported)} source changes and translated {len(supported)} controls.")


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the import routing mapping for {name}")
    work.mkdir(parents=True, exist_ok=True)
    fixture = work / "fixture_test.go"
    with tempfile.TemporaryDirectory(dir=work) as temp:
        scratch = Path(temp)
        extractor = scratch / "extract"
        subprocess.run(["go", "build", "-o", extractor, HERE / "project.go"], check=True,
                       env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
        layout = work / "RoutingLayout.lean"
        with layout.open("wb") as out:
            subprocess.run([extractor, node, fixture], stdout=out, check=True)
        compare(layout)
        controls(node, work, extractor, scratch)

    files = {node / "core/routing_record_test.go": HERE / "record_test.go",
             node / "core/routing_fixture_test.go": fixture}
    if any(p.exists() for p in files):
        raise SystemExit("Routing test overlay target already exists")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(p): str(src) for p, src in files.items()}}))
    rows = work / "RoutingRows.lean"
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-timeout=2m", "-overlay", overlay, "-v",
        "-run", "^TestRoutingRecord$", "./core",
    ], cwd=node, env={**os.environ, "GHOST_ROUTING_ROWS": str(rows)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestRoutingRecord (") != 1:
        raise SystemExit("The routing fixture must run exactly once")
    compare(rows)


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
