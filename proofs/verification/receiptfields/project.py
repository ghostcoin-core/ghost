"""Rebuild the pinned receipt projection and compare compiled node reads."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TESTS = ("ReceiptFieldReads", "ReceiptFieldCodes")
PINS = {
    "common/types.go": "3668b91bd6ba0fff1e099a9a7af0437f36d37d003744507e2fab0dacafe8de22",
    "core/types/receipt.go": "62e98f2ac5bef9a2a53413b404585d75bc5a9a1e9fa9b7a1877c36efdf0dcda1",
    "core/types/log.go": "66814e96d565f73b4dd5b59b13b3e73a38a7f944833f0d2ccbd2efcc2fcb4105",
    "core/types/gen_log_rlp.go": "880be31a10f2579cdfc85bc3d3aa495d51f063d59bde17730466fb0edca04f82",
    "core/types/transaction.go": "281c5260f45dc163731c0f1afcd2e1a01416663b87c7b6ef7ce6735ed8057e7c",
    "core/types/transaction_signing.go": "c26e8c95378ad20165ac69fc6adb856b61eaaede3db5e8e0f7d3a53260e25154",
    "core/types/bloom9.go": "2bfb23635c985b4c869a72482b567c71fcdd7fe12b86bda2ce962a1b1aa5b7f1",
    "core/types/block.go": "c0c0326354344fa22d6b691b1f29b4d8ca2513c48ddd51f896f57cdcdaa2189e",
    "core/types/tx_ghost_private.go": "5c244e7613c101c2dc45fde9af6b2deb922ad06241ddd88972ef4f9d1f5a7974",
    "core/types/tx_ghost_account.go": "4a708a70db2062081d11f96f961d9cca670131ebfd5d953b7cb950ccaae3e099",
    "core/types/tx_ghost_policy.go": "284acf2fc904deada415df5db91bef67d98699ba50b1441c4cf3cc76a417d212",
    "core/types/tx_ghost_action.go": "3f2ee91865ea187ab5e6a7269bacbe03433722860f5aa15162a0c70e3f391e23",
    "core/types/tx_ghost_bundle.go": "05a356655df43c25d63a1e5e9b3a5a7b40bdc12f398bf8ddedaead0234377646",
    "core/types/tx_ghost_public_root.go": "d725896c2eb9a00b9cbef0cbc297438d6e90d23054ffba95036801bbf378a451",
    "core/types/tx_ghost_direct_reveal.go": "aa7647f11587e676adebafb3b15df0ae435bc7718a61f00f8888f65e55c06642",
    "core/rawdb/accessors_chain.go": "bb8ac0534f19fbb9c3d337e29966b8303afbefbcd48cada94c51f929f231b7c5",
    "core/rawdb/accessors_indexes.go": "f9406af7f00f9e92fc01f8d30e4442a48d9215f609d646715c7756134f18ade2",
    "core/blockchain.go": "a99e28bd28875cb409aa82f10bf403275f99d29ef80cbeeafb655e10a1ec81be",
    "params/ghost/testnet.go": "dac348cfb964872a8dc7d06ecb41575e46bfb86016e404db931f4d3214e16ef8",
    "params/ghost/internalnet.go": "dd60ebf403086820fbe6f6fd5cb9c76841882a27916151033af0de83b6fa732f",
    "core/ghost_account_tx_test.go": "b50731e38885d0848e823d750fab3badfe5e5810cb2173cea415345f342401e0",
    "core/rawdb/database.go": "a7a20b2e41ca1abf5534cab483a04a4ab4f41b23caf87ca0793de204ee1fa6d8",
    "core/rawdb/schema.go": "a078919b75e8b0679e5b329650d2e9a9c4fdd3f137df204aba33053a8deca193",
    "ethdb/pebble/pebble.go": "5b2f9d4e50dc2aa8e11312d8f93ec8fd7437a4e36c962321813ba6a3988503a8",
    "core/state_processor.go": "425192e57710ac245158745079d365891af36e5e8e47bbf7789a40cc6ea7845e",
    "core/state_transition.go": "6255657bf74863885670a4217d1cd266d642a20076c617f056f6ff77cf707032",
    "core/state/statedb.go": "9f1abd2db785386899d9cabbbd3d2bd4a51001d1d63ed4c6fff6fb09f04812c8",
}


def controls(tool, node, work, layout):
    # Exercise the projection separately from digest matching. The changed
    # Go files live only in this directory and are never used by the node.
    modified = work / "modified"
    for name in PINS:
        dest = modified / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes((node / name).read_bytes())
    r = "core/types/receipt.go"
    chain = "core/rawdb/accessors_chain.go"
    changes = (
        (r, "receiptStatusSuccessfulRLP = []byte{0x01}",
         "receiptStatusSuccessfulRLP = []byte{0x02}", None),
        (r, "if len(b) <= 1", "if len(b) <= 2", None),
        (r, "case DynamicFeeTxType, AccessListTxType, BlobTxType, GhostRevealTxType,",
         "case DynamicFeeTxType, AccessListTxType, BlobTxType,", None),
        (r, "case AccessListTxType, DynamicFeeTxType, BlobTxType, GhostRevealTxType,",
         "case AccessListTxType, DynamicFeeTxType, BlobTxType,", None),
        (r, "Bloom             Bloom\n\tLogs              []*Log\n}",
         "Logs              []*Log\n\tBloom             Bloom\n}", None),
        (r, "w.WriteUint64(r.CumulativeGasUsed)", "w.WriteUint64(r.GasUsed)",
         "ReceiptForStorage.EncodeRLP"),
        (r, "r.Bloom = CreateBloom(Receipts{(*Receipt)(r)})", "r.Bloom = Bloom{}",
         "ReceiptForStorage.DecodeRLP"),
        (r, "(*ReceiptForHistory)(r).DecodeRLP(s)", "s.Decode(r)", "ReceiptForStorage.DecodeRLP"),
        (r, "(*Receipt)(r).setStatus(stored.PostStateOrStatus)", "(*Receipt)(r).setStatus(nil)",
         "ReceiptForHistory.DecodeRLP"),
        (chain, "data := ReadReceiptsRLP(db, hash, number)\n\treturn decodeRawReceipts(data, hash)",
         "return nil", "ReadRawReceipts"),
        (chain, "receipts[i] = (*types.Receipt)(storageReceipt)", "receipts[i] = nil", "decodeRawReceipts"),
        (r, "len(txs) != len(rs)", "len(txs) < len(rs)", "derive count guard"),
        (r, "rs[i].TxHash = txs[i].Hash()", "rs[i].TxHash = hash", None),
        (r, "rs[i].Logs[j].TxIndex = uint(i)", "rs[i].Logs[j].TxIndex = uint(j)", None),
        (r, "rs[i].Logs[j].TxHash = rs[i].TxHash", "rs[i].Logs[j].TxHash = hash", None),
        (r, "logIndex++", "logIndex--", None),
        (r, "rs[i].CumulativeGasUsed - rs[i-1].CumulativeGasUsed",
         "rs[i].CumulativeGasUsed + rs[i-1].CumulativeGasUsed", None),
        (r, "txs[i].Type() != GhostPublicRootTxType", "txs[i].Type() != GhostBindingTxType", None),
        (r, "from = binding.Account()", "from = common.Address{}", "Receipts.DeriveFields"),
        ("core/types/gen_log_rlp.go", "w.WriteBytes(obj.Data)", "w.WriteBytes(nil)", "Log.EncodeRLP"),
        ("core/types/tx_ghost_account.go", "if tip.Cmp(tx.GasTipCap) > 0",
         "if tip.Cmp(tx.GasTipCap) < 0", "GhostAccountTx.effectiveGasPrice"),
        (chain, "logs[i] = receipt.Logs", "logs[i] = nil", "ReadLogs"),
        (chain, "baseFee = big.NewInt(0)", "baseFee = big.NewInt(1)", "ReadReceipts"),
        ("core/rawdb/accessors_indexes.go", "if receipt.TxHash == hash",
         "if receipt.TxHash != hash", "ReadReceipt"),
        ("core/blockchain.go", "if removed {", "if !removed {", "BlockChain.collectLogs"),
    )
    for name, old, new, rejection in changes:
        path = modified / name
        original = path.read_text()
        if original.count(old) != 1:
            raise SystemExit(f"Review receipt control for {old}")
        path.write_text(original.replace(old, new))
        result = subprocess.run([tool, modified], capture_output=True, check=False)
        path.write_text(original)
        if rejection:
            expected = f"receipt mapping: {rejection}".encode()
            if result.returncode == 0 or expected not in result.stderr:
                raise SystemExit(f"Expected {rejection} to reject {new}")
        elif result.returncode != 0 or result.stdout == layout:
            raise SystemExit(f"Expected a changed projection for {new}")
        elif new == "logIndex--":
            (modified / "ReceiptLayout.lean").write_bytes(result.stdout)
    print(f"Checked {len(changes)} receipt source controls.", flush=True)


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review receipt projection for {name}")
    work.mkdir()
    tool = work / "project"
    subprocess.run(["go", "build", "-p=1", "-o", tool, HERE / "project.go"], check=True,
                   env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
    layout = subprocess.check_output([tool, node])
    if layout != (HERE / "ReceiptLayout.lean").read_bytes():
        raise SystemExit("Receipt layout changed")
    (work / "ReceiptLayout.lean").write_bytes(layout)
    controls(tool, node, work, layout)

    target = node / "core/receipt_fields_verify_test.go"
    if target.exists():
        raise SystemExit("Receipt overlay path already exists")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(target): str(HERE / "record_test.go")}}))
    rows = work / "ReceiptObserved.lean"
    codes = work / "ReceiptCodes.lean"
    result = subprocess.run([
        "go", "test", "-p=1", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^Test(" + "|".join(TESTS) + ")$", "./core",
    ], cwd=node, text=True, check=False, stdout=subprocess.PIPE,
        env={**os.environ, "GHOST_RECEIPT_ROWS": str(rows), "GHOST_RECEIPT_CODES": str(codes)})
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for test in TESTS:
        if result.stdout.count(f"--- PASS: Test{test} (") != 1:
            raise SystemExit(f"Expected one pass for Test{test}")
    for path in (rows, codes):
        if path.read_bytes() != (HERE / path.name).read_bytes():
            raise SystemExit(f"Compiled receipt observations changed in {path.name}")


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
