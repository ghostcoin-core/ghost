"""Rebuild the receipt import model and record runs of the pinned implementation."""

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
    "core/blockchain.go": "a99e28bd28875cb409aa82f10bf403275f99d29ef80cbeeafb655e10a1ec81be",
    "core/rawdb/accessors_chain.go": "bb8ac0534f19fbb9c3d337e29966b8303afbefbcd48cada94c51f929f231b7c5",
    "core/rawdb/freezer.go": "8ea95588a2d181aab954ee5c37c2680169540678984ab2d0b9f0a8f089f8a80d",
    "ethdb/batch.go": "e4507e1524f6105de42a9a3260eca0e60884de4e85c5d6879d5f60933fbcc3b7",
    "core/types/transaction.go": "281c5260f45dc163731c0f1afcd2e1a01416663b87c7b6ef7ce6735ed8057e7c",
    "eth/downloader/downloader.go": "2a6ea62b665232c709d22f590debe34df9c4968ae6b56bab0a2d23ca0043d9fa",
    "core/blockchain_reader.go": "7f6725b691b6bebd0851731cf3e2f41d4b7e42357999270f41652d35436cfc6e",
    "core/headerchain.go": "51dc839b642f286e9f42617a8bea7f8cb326a475cf9248a12e0b0b716831c9d3",
    "core/forkchoice.go": "86093f8c6592b84dea6600749ae8f1747491e6e3e140563b04f600ae90c65d3d",
    "ethdb/memorydb/memorydb.go": "7cecca032189dba2a25d297db782a13817c017cd3573563fe0897b07981c4eb9",
    "core/rawdb/freezer_batch.go": "8d107f8cbce26e477583b018c52f220fc61acd79e93cbd49337a6e60b0218afa",
    "core/rawdb/schema.go": "a078919b75e8b0679e5b329650d2e9a9c4fdd3f137df204aba33053a8deca193",
    "core/rawdb/ancient_scheme.go": "d95471576f7dcb62e8eddd9df9798c2c7304932b5edc6edec336087fe8e3e547",
    "internal/syncx/mutex.go": "845781304a53f803ca8d2500e86267270a2af1d1961321af9f6474eb5653d3cc",
    "core/types/block.go": "c0c0326354344fa22d6b691b1f29b4d8ca2513c48ddd51f896f57cdcdaa2189e",
}


def controls(scratch, extractor, work):
    # Changes apply after checking pins, each in a fresh copy of the function.
    core = "core/blockchain.go"
    writer = (core, "(bc *BlockChain) InsertReceiptChain")
    chain = "core/rawdb/accessors_chain.go"
    tx = "core/types/transaction.go"
    download = "eth/downloader/downloader.go"
    caller = (download, "(d *Downloader) commitSnapSyncData")
    unsupported = (
        (caller, "if len(results) == 0", "if len(results) == 1"),
        (caller, "receipts[i] = result.Receipts", "receipts[0] = result.Receipts"),
        (caller, "blocks, receipts, d.ancientLimit", "blocks, receipts, 0"),
        ((download, "(d *Downloader) commitPivotBlock"), "[]types.Receipts{result.Receipts}", "nil"),
        (writer, "defer bc.wg.Done()", "bc.wg.Done()"),
        (writer, "prev := blockChain[i-1]", "prev := blockChain[0]"),
        (writer, "prev.NumberU64()+1", "prev.NumberU64()"),
        (writer, "block.ParentHash() != prev.Hash()", "block.ParentHash() == prev.Hash()"),
        (writer, "len(blockChain) == 0", "len(blockChain) == 1"),
        (writer, "len(receiptChain) < len(blockChain)", "len(receiptChain) <= len(blockChain)"),
        (writer, "if block == nil", "if block != nil"),
        (writer, "prev.NumberU64() == math.MaxUint64", "prev.NumberU64() == 0"),
        (writer, "return i, fmt.Errorf(\"non contiguous", "return 0, fmt.Errorf(\"non contiguous"),
        (writer, "split = i + 1", "split = i"),
        (writer, "blockChain[:split:split]", "blockChain[:split+1]"),
        (writer, "receiptChain[:split:split]", "receiptChain[:split+1]"),
        (writer, "receiptChain[split:len(blockChain):len(blockChain)]", "receiptChain[split:]"),
        (writer, "if tx == nil", "if tx != nil"),
        (writer, "return len(blockChain) - 1", "return 0"),
        (writer, "if td == nil", "if td != nil"),
        (writer, "tx.BlobTxSidecar() != nil", "tx.BlobTxSidecar() == nil"),
        ((tx, "(tx *Transaction) BlobTxSidecar"), "return blobtx.Sidecar", "return nil"),
        (writer, "if !bc.chainmu.TryLock()", "if bc.chainmu.TryLock()"),
        (writer, "defer bc.chainmu.Unlock()", "bc.chainmu.Unlock()"),
        (writer, "bc.CurrentSnapBlock(), head.Header()", "bc.CurrentBlock(), head.Header()"),
        (writer, "else if !reorg", "else if reorg"),
        (writer, "bc.currentSnapBlock.Store", "bc.currentBlock.Store"),
        ((chain, "WriteHeadFastBlockHash"), "db.Put(headFastBlockKey", "db.Put(headBlockKey"),
        (writer, "first.NumberU64() == 1", "first.NumberU64() == 0"),
        (writer, "frozen == 0", "frozen != 0"),
        (writer, "bc.HasHeader(last.Hash()", "bc.HasHeader(first.Hash()"),
        (writer, "bc.GetTd(first.Hash()", "bc.GetTd(last.Hash()"),
        (writer, "if err := bc.db.Sync(); err != nil", "if err := bc.db.Sync(); err == nil"),
        (writer, "if !updateHead(", "if updateHead("),
        (writer, "return 0, errSideChainReceipts", "return 0, nil"),
        (("core/rawdb/freezer.go", "(f *Freezer) TruncateHead"), "oitems <= items", "oitems >= items"),
        (writer, "if block.NumberU64() == 0", "if block.NumberU64() == 1"),
        (writer, "rawdb.DeleteBlockWithoutNumber(", "rawdb.DeleteBlock("),
        (writer, "canonHashes[nh.Hash]; !canon", "canonHashes[nh.Hash]; canon"),
        (writer, "rawdb.DeleteHeader(batch, nh.Hash, nh.Number)", "rawdb.DeleteHeader(batch, nh.Hash, 0)"),
        ((chain, "DeleteHeader"), "headerNumberKey(hash)", "headerHashKey(number)"),
        ((chain, "WriteAncientBlocks"), "range receipts[i]", "range receipts[0]"),
        ((chain, "WriteAncientBlocks"), "if i > 0", "if i >= 0"),
        ((chain, "writeAncientBlock"), "num, td)", "num, header.Difficulty)"),
        (writer, "skipPresenceCheck = false", "skipPresenceCheck = true"),
        ((core, "(bc *BlockChain) insertStopped"), "bc.procInterrupt.Load()", "false"),
        (writer, "if bc.insertStopped()", "if !bc.insertStopped()"),
        (writer, "bc.HasHeader(block.Hash()", "bc.HasHeader(block.ParentHash()"),
        (writer, "bc.HasBlock(block.Hash()", "bc.HasBlock(block.ParentHash()"),
        (writer, "skipPresenceCheck = true", "skipPresenceCheck = false"),
        (writer, "block.NumberU64(), receiptChain[i])", "block.NumberU64(), receiptChain[0])"),
        ((chain, "WriteReceipts"), "storageReceipts[i] =", "storageReceipts[0] ="),
        ((chain, "WriteBodyRLP"), "blockBodyKey(number, hash)", "blockReceiptsKey(number, hash)"),
        (writer, "batch.Reset()", "batch.ValueSize()"),
        (writer, "if len(ancientBlocks) > 0", "if len(ancientBlocks) > 1"),
        (writer, "err == errInsertionInterrupted", "err != errInsertionInterrupted"),
        (writer, "writeLive(liveBlocks, liveReceipts)", "writeLive(liveBlocks, ancientReceipts)"),
        (writer, "return n, err", "return 0, err"),
    )
    first = ('if err := op.Append(ChainFreezerHeaderTable, num, header); err != nil {\n'
             '\t\treturn fmt.Errorf("can\'t append block header %d: %v", num, err)\n\t}')
    second = ('if err := op.Append(ChainFreezerBodiesTable, num, block.Body()); err != nil {\n'
              '\t\treturn fmt.Errorf("can\'t append block body %d: %v", num, err)\n\t}')
    receipts = "DeleteReceipts(db, hash, number)"
    header = "deleteHeaderWithoutNumber(db, hash, number)"
    supported = (
        ("cut", writer, "block.NumberU64() <= ancientLimit", "block.NumberU64() < ancientLimit"),
        ("blob", (tx, None), "BlobTxType       = 0x03", "BlobTxType       = 0x04"),
        ("height", writer, "Cmp(head.Number()) >= 0", "Cmp(head.Number()) > 0"),
        ("rollback", writer, "TruncateHead(previousSnapBlock + 1)", "TruncateHead(previousSnapBlock)"),
        ("columns", (chain, "writeAncientBlock"), f"{first}\n\t{second}", f"{second}\n\t{first}"),
        ("cleanup", (chain, "DeleteBlockWithoutNumber"), f"{receipts}\n\t{header}", f"{header}\n\t{receipts}"),
        ("index", writer, 'return split + i, fmt.Errorf("containing header', 'return i, fmt.Errorf("containing header'),
        ("threshold", writer, "batch.ValueSize() >= ethdb.IdealBatchSize", "batch.ValueSize() > ethdb.IdealBatchSize"),
        ("limit", ("ethdb/batch.go", None), "IdealBatchSize = 100 * 1024", "IdealBatchSize = 101 * 1024"),
        ("final", writer, "batch.ValueSize() > 0", "batch.ValueSize() >= 0"),
    )

    def change(location, before, after):
        file, method = location
        path = scratch / file
        source = path.read_text()
        start = source.index("func " + method + "(") if method else 0
        end = source.index("\n}", start) if method else len(source)
        if before not in source[start:end]:
            raise SystemExit(f"Missing receipt import source control in {file} at {before!r}")
        path.write_text(source[:start] + source[start:].replace(before, after, 1))
        try:
            return subprocess.run([extractor, scratch], capture_output=True, text=True, check=False)
        finally:
            path.write_text(source)

    for location, before, after in unsupported:
        result = change(location, before, after)
        if result.returncode != 1 or not result.stderr.startswith("unsupported receipt import AST:"):
            raise SystemExit(f"Expected rejection of {after!r}.\n{result.stderr}")
    for label, location, before, after in supported:
        result = change(location, before, after)
        result.check_returncode()
        altered = work / label / "ReceiptImportLayout.lean"
        altered.parent.mkdir(exist_ok=True)
        altered.write_text(result.stdout)
    print(f"Rejected {len(unsupported)} source changes and translated {len(supported)} controls.")


def project(node, work):
    if work == HERE:
        raise SystemExit("Use a separate output directory for receipt import")
    work.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        scratch = Path(tmp)
        for name, digest in PINS.items():
            target = scratch / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(node / name, target)
            if sha256(target.read_bytes()).hexdigest() != digest:
                raise SystemExit(f"Review receipt import for {name}")
        extractor = scratch / "extract"
        subprocess.run(["go", "build", "-o", extractor, HERE / "project.go"], check=True,
                       env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
        layout = work / "ReceiptImportLayout.lean"
        layout.write_bytes(subprocess.check_output([extractor, scratch]))
        if layout.read_bytes() != (HERE / layout.name).read_bytes():
            raise SystemExit("Receipt import projection changed")
        controls(scratch, extractor, work)

    dest = node / "core/receipt_import_projection_test.go"
    if dest.exists():
        raise SystemExit("Receipt import overlay already present")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(dest): str(HERE / "record_test.go")}}))
    rows = work / "ReceiptImportRows.lean"
    rows.unlink(missing_ok=True)
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-timeout=2m", "-overlay", overlay,
        "-run", "^TestReceiptImportProjection$", "-v", "./core",
    ], cwd=node, env={**os.environ, "GHOST_RECEIPT_IMPORT_ROWS": str(rows)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestReceiptImportProjection (") != 1:
        raise SystemExit("Expected one compiled receipt import pass")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Review the compiled receipt import observations")


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
