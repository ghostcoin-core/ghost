"""Rebuild the head writer model and record runs of the pinned implementation."""

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PINS = {
    "core/blockchain.go": "4bc72e1ca822e66aaa32751521d91be3426e6808adc24c0d7f0b81e763e8ebd1",
    "core/headerchain.go": "51dc839b642f286e9f42617a8bea7f8cb326a475cf9248a12e0b0b716831c9d3",
    "core/blockchain_reader.go": "7f6725b691b6bebd0851731cf3e2f41d4b7e42357999270f41652d35436cfc6e",
    "core/rawdb/accessors_chain.go": "28faf7c12e687ca73e1f9f4da9561fbfb4c53b0dd85a954420fb29021d7a7e01",
    "core/rawdb/accessors_ghosttree.go": "f9e2f9e1251564819fc74aec067e4918dd4c69588ca8b0489646ba7e7c8dd963",
    "core/rawdb/accessors_indexes.go": "f9406af7f00f9e92fc01f8d30e4442a48d9215f609d646715c7756134f18ade2",
    "core/rawdb/schema.go": "a078919b75e8b0679e5b329650d2e9a9c4fdd3f137df204aba33053a8deca193",
    "core/ghosttree/roots.go": "222a5dd6f95761089516649d4286b931dd41115013da77b87589876070281530",
    "common/types.go": "3668b91bd6ba0fff1e099a9a7af0437f36d37d003744507e2fab0dacafe8de22",
    "log/root.go": "51e03569e364700856a3904ae4d1076f3d6aa9a660f9be9f263bcb5fe2101f05",
    "core/types/block.go": "c0c0326354344fa22d6b691b1f29b4d8ca2513c48ddd51f896f57cdcdaa2189e",
    "core/rawdb/accessors_ghosttree_history.go": "43609016c99e521812c3e6b6726545861b24e08c7ca9234faaa294e562827fac",
    "ethdb/batch.go": "e4507e1524f6105de42a9a3260eca0e60884de4e85c5d6879d5f60933fbcc3b7",
    "core/types/header_ghost.go": "41ed58d1b2fe7a5d25b76792b2fde7eff75b0cb2e0a050278d98e6ae0cac56f4",
}


def controls(scratch, extractor, work):
    # Each change applies to one function in a fresh copy, after the digests
    # have been checked. A source pin alone cannot satisfy these tests.
    writer = ("core/blockchain.go", "(bc *BlockChain) writeHeadBlock")
    root = ("core/blockchain.go", "(bc *BlockChain) moveRootIndex")
    sync = ("core/blockchain.go", "(bc *BlockChain) syncTreeHistory")
    header = ("core/headerchain.go", "(hc *HeaderChain) SetCurrentHeader")
    chain = "core/rawdb/accessors_chain.go"
    index = "core/rawdb/accessors_indexes.go"
    tree = "core/rawdb/accessors_ghosttree.go"
    schema = "core/rawdb/schema.go"
    unsupported = (
        (writer, "bc.db.NewBatch()", "bc.db.NewBatchWithSize(1024)"),
        (writer, "WriteHeadHeaderHash(batch", "WriteHeadHeaderHash(bc.db"),
        (writer, "WriteHeadBlockHash(batch, block.Hash()", "WriteHeadBlockHash(batch, block.ParentHash()"),
        (writer, "block.NumberU64()", "block.NumberU64()-1"),
        (writer, "bc.moveRootIndex(batch,", "bc.moveRootIndex(bc.db,"),
        (writer, "batch.Write(); err != nil", "batch.Write(); err == nil"),
        (writer, "log.Crit(", "log.Error("),
        (writer, "bc.syncTreeHistory(block.Header())", "bc.syncTreeHistory(bc.CurrentBlock())"),
        (root, "ghosttree.MoveRootIndex(bc.db, bc, batch", "ghosttree.MoveRootIndex(bc.db, bc, bc.db"),
        (root, "rawdb.DeleteGhostRootIndexHead(batch)", "rawdb.DeleteGhostRootIndexHead(bc.db)"),
        (root, "log.Crit(", "log.Error("),
        (sync, "if bc.treeHistory == nil", "if bc.treeHistory != nil"),
        (header, "hc.currentHeader.Store(head)", "hc.currentHeader.Store(hc.genesisHeader)"),
        (header, "head.Hash()", "head.ParentHash"),
        ((chain, "WriteHeadBlockHash"), "db.Put(headBlockKey", "db.Put(headHeaderKey"),
        ((chain, "WriteHeadFastBlockHash"), "err != nil", "err == nil"),
        ((chain, "ReadHeaderNumber"), "len(data) != 8", "len(data) < 8"),
        ((chain, "ReadHeadBlock"), "ReadHeadBlockHash(db)", "ReadHeadHeaderHash(db)"),
        ((chain, "ReadHeadHeader"), "headHeaderNumber == nil", "headHeaderNumber != nil"),
        ((chain, "ReadBlock"), "body == nil", "body != nil"),
        ((chain, "ReadCanonicalHash"), "headerHashKey(number)", "headerHashKey(number+1)"),
        ((index, "WriteTxLookupEntriesByBlock"), "tx.Hash()", "block.Hash()"),
        ((index, "writeTxLookupEntry"), "txLookupKey(hash)", "headerNumberKey(hash)"),
        ((index, "ReadTxLookupEntry"), "len(data) == 0", "len(data) == 1"),
        ((index, "ReadTransaction"), "tx.Hash() == hash", "tx.Hash() != hash"),
        (("core/blockchain_reader.go", "(bc *BlockChain) GetTransactionLookup"),
         "if !progress.Done()", "if progress.Done()"),
        (("core/blockchain_reader.go", "(bc *BlockChain) GetTransactionLookup"),
         "bc.txLookupCache.Add(hash,", "bc.txLookupCache.Add(blockHash,"),
        ((tree, "DeleteGhostRootIndexHead"), "ghostRootIndexHeadKey", "headBlockKey"),
        ((tree, "WriteGhostRootIndexHead"), "copy(data[8:]", "copy(data[7:]"),
        ((schema, "encodeBlockNumber"), "binary.BigEndian", "binary.LittleEndian"),
        ((schema, "headerHashKey"), "headerHashSuffix", "headerTDSuffix"),
        (("log/root.go", "Crit"), "os.Exit(1)", "os.Exit(0)"),
    )
    first = "rawdb.WriteHeadHeaderHash(batch, block.Hash())"
    second = "rawdb.WriteHeadFastBlockHash(batch, block.Hash())"
    snap = "bc.currentSnapBlock.Store(block.Header())"
    block = "bc.currentBlock.Store(block.Header())"
    gauge = "headFastBlockGauge.Update(int64(block.NumberU64()))"
    supported = (
        ("puts", writer, f"{first}\n\t{second}", f"{second}\n\t{first}"),
        ("caches", writer, f"{snap}\n\t{gauge}\n\n\t{block}", f"{block}\n\t{gauge}\n\n\t{snap}"),
        ("reader", (chain, "ReadHeadFastBlockHash"), "db.Get(headFastBlockKey)", "db.Get(headBlockKey)"),
        ("ancient", (chain, "ReadCanonicalHash"), "len(data) == 0", "len(data) != 0"),
        ("width", (index, "ReadTxLookupEntry"), "len(data) < common.HashLength", "len(data) <= common.HashLength"),
        ("key", (schema, None), '[]byte("LastFast")', '[]byte("LastBlock")'),
    )

    def change(location, before, after):
        file, method = location
        path = scratch / file
        source = path.read_text()
        start = source.index("func " + method + "(") if method else 0
        end = source.index("\n}", start) if method else len(source)
        if before not in source[start:end]:
            raise SystemExit(f"Missing head writer source control in {file} at {before!r}")
        path.write_text(source[:start] + source[start:].replace(before, after, 1))
        try:
            return subprocess.run([extractor, scratch], capture_output=True, text=True, check=False)
        finally:
            path.write_text(source)

    for location, before, after in unsupported:
        result = change(location, before, after)
        if result.returncode != 1 or not result.stderr.startswith("unsupported head AST:"):
            raise SystemExit(f"Expected rejection of {after!r}.\n{result.stderr}")
    for label, location, before, after in supported:
        result = change(location, before, after)
        result.check_returncode()
        altered = work / label / "HeadLayout.lean"
        altered.parent.mkdir(exist_ok=True)
        altered.write_text(result.stdout)
    print(f"Rejected {len(unsupported)} source changes and translated {len(supported)} controls.")


def project(node, work):
    work.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        scratch = Path(tmp)
        for name, digest in PINS.items():
            target = scratch / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(node / name, target)
            if sha256(target.read_bytes()).hexdigest() != digest:
                raise SystemExit(f"Review head publication for {name}")
        extractor = scratch / "extract"
        subprocess.run(["go", "build", "-o", extractor, HERE / "project.go"], check=True,
                       env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
        layout = work / "HeadLayout.lean"
        layout.write_bytes(subprocess.check_output([extractor, scratch]))
        if layout.read_bytes() != (HERE / layout.name).read_bytes():
            raise SystemExit("Head writer projection changed")
        controls(scratch, extractor, work)

    dest = node / "core/head_publication_test.go"
    if dest.exists():
        raise SystemExit("Head writer overlay already present")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(dest): str(HERE / "record_test.go")}}))
    rows = work / "HeadRows.lean"
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-timeout=2m", "-overlay", overlay,
        "-run", "^TestHead(Projection|Readers|Critical|Accepted)$", "-v", "./core",
    ], cwd=node, env={**os.environ, "GHOST_HEAD_ROWS": str(rows), "GHOST_HEAD_CHILD": ""},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for name in ("Projection", "Readers", "Critical", "Accepted"):
        if result.stdout.count(f"--- PASS: TestHead{name} (") != 1:
            raise SystemExit(f"Expected one compiled TestHead{name} pass")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Review the compiled head observations")


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
