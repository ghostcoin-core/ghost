"""Project canonical branch replacement and compare two observable phases."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/blockchain.go": "a99e28bd28875cb409aa82f10bf403275f99d29ef80cbeeafb655e10a1ec81be",
    "core/types/transaction.go": "281c5260f45dc163731c0f1afcd2e1a01416663b87c7b6ef7ce6735ed8057e7c",
    "core/rawdb/accessors_chain.go": "bb8ac0534f19fbb9c3d337e29966b8303afbefbcd48cada94c51f929f231b7c5",
    "core/rawdb/accessors_indexes.go": "f9406af7f00f9e92fc01f8d30e4442a48d9215f609d646715c7756134f18ade2",
    "core/blockchain_reader.go": "7f6725b691b6bebd0851731cf3e2f41d4b7e42357999270f41652d35436cfc6e",
}


def controls(work, exe, sources, layout):
    chain, difference, canonical, lookup, reader = sources
    # These trials use the parser directly to test it separately from
    # the source pins. The first three also change executable equations.
    for tag, file, before, after in (
        ("Length", chain, "oldBlock.NumberU64() > newBlock.NumberU64()",
         "oldBlock.NumberU64() < newBlock.NumberU64()"),
        ("Meet", chain, "oldBlock.Hash() == newBlock.Hash()", "oldBlock.Hash() != newBlock.Hash()"),
        ("Gap", chain, "if hash == (common.Hash{}) {\n\t\t\tbreak",
         "if hash != (common.Hash{}) {\n\t\t\tbreak"),
        ("Load", chain, "bc.GetBlock(oldHead.Hash(), oldHead.Number.Uint64())",
         "bc.GetBlock(oldHead.Hash(), 0)"),
        ("Left", chain, "oldBlock = bc.GetBlock(oldBlock.ParentHash(), oldBlock.NumberU64()-1) {",
         "oldBlock = bc.GetBlock(oldBlock.Hash(), oldBlock.NumberU64()-1) {"),
        ("Right", chain, "newBlock = bc.GetBlock(newBlock.ParentHash(), newBlock.NumberU64()-1) {",
         "newBlock = bc.GetBlock(newBlock.ParentHash(), newBlock.NumberU64()) {"),
        ("Lookup", chain, "bc.txLookupCache.Purge()", "bc.blockCache.Purge()"),
        ("Replay", chain, "bc.writeHeadBlock(newChain[i])", "bc.writeHeadBlock(newChain[0])"),
        ("Dropped", chain, "types.HashDifference(deletedTxs, addedTxs)",
         "types.HashDifference(addedTxs, deletedTxs)"),
        ("Cut", chain, "number = newChain[1].NumberU64()", "number = newChain[0].NumberU64()"),
        ("Marker", chain, "rawdb.DeleteCanonicalHash(indexesBatch, i)",
         "rawdb.DeleteCanonicalHash(indexesBatch, number)"),
        ("ReadKey", reader, "block := rawdb.ReadBlock(bc.db, hash, number)",
         "block := rawdb.ReadBlock(bc.db, hash, 0)"),
        ("TxKey", lookup, "db.Delete(txLookupKey(hash))", "db.Delete(headerNumberKey(hash))"),
        ("HeightKey", canonical, "db.Delete(headerHashKey(number))", "db.Delete(headerHashKey(0))"),
        ("Kept", difference, "if _, ok := remove[hash]; !ok {", "if _, ok := remove[hash]; ok {"),
    ):
        text = file.read_text()
        prefix, suffix = "", ""
        if file == chain:
            start = text.index("func (bc *BlockChain) reorg(")
            end = text.index("\n}", start)
            prefix, text, suffix = text[:start], text[start:end], text[end:]
        if text.count(before) != 1:
            raise SystemExit(f"Review reorganization control {tag}")
        trial = work / f"Changed{tag}.go"
        trial.write_text(prefix + text.replace(before, after) + suffix)
        files = [trial if p == file else p for p in sources]
        run = subprocess.run([exe, *files], capture_output=True, check=False)
        if tag in ("Length", "Meet", "Gap"):
            if run.returncode or run.stdout == layout:
                raise SystemExit(f"Expected a different projected {tag} comparison")
            (work / f"Changed{tag}.lean").write_bytes(run.stdout)
        elif not run.returncode or b"review reorganization" not in run.stderr:
            raise SystemExit(f"Expected rejection of {tag} statement")


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review branch replacement source {name}")
    work.mkdir()
    exe = work / "project"
    subprocess.run(["go", "build", "-o", exe, HERE / "project.go"],
                   env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"}, check=True)
    files = [node / name for name in PINS]
    layout = work / "ReorgLayout.lean"
    result = subprocess.check_output([exe, *files])
    if result != (HERE / layout.name).read_bytes():
        raise SystemExit("Review the extracted branch replacement")
    layout.write_bytes(result)
    controls(work, exe, files, result)

    rows = work / "ReorgRows.lean"
    overlay = work / "overlay.json"
    dst = node / "core/reorganization_trace_test.go"
    if dst.exists():
        raise SystemExit("Branch replacement fixture conflicts with existing node source")
    overlay.write_text(json.dumps({"Replace": {str(dst): str(HERE / "record_test.go")}}))
    test = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-v", "-overlay", overlay,
        "-run", "^TestReorganizationProjection$", "./core"
    ], cwd=node, env={**os.environ, "GHOST_REORG_ROWS": str(rows)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(test.stdout, end="", flush=True)
    test.check_returncode()
    if test.stdout.count("--- PASS: TestReorganizationProjection (") != 1:
        raise SystemExit("Expected exactly one compiled branch replacement test")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Review the compiled canonical marker observations")


if __name__ == "__main__":
    project(*(Path(p).resolve() for p in sys.argv[1:]))
