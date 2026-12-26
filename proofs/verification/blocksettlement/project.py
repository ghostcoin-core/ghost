"""Rebuild two branches through the pinned processor and reopen both archives."""

from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys


HERE = Path(__file__).resolve().parent
require = runpy.run_path(str(HERE.parent / "check-openings.py"))["require"]
PINS = {
    "core/chain_makers.go": "67c960bcacd274d6a705b92af779a50800dfad3359237950a6702c6bce3ed226",
    "core/ghost_account_tx_test.go": "b50731e38885d0848e823d750fab3badfe5e5810cb2173cea415345f342401e0",
    "core/blockchain.go": "a99e28bd28875cb409aa82f10bf403275f99d29ef80cbeeafb655e10a1ec81be",
    "core/blockchain_reader.go": "7f6725b691b6bebd0851731cf3e2f41d4b7e42357999270f41652d35436cfc6e",
    "core/state_processor.go": "425192e57710ac245158745079d365891af36e5e8e47bbf7789a40cc6ea7845e",
    "core/state_transition.go": "6255657bf74863885670a4217d1cd266d642a20076c617f056f6ff77cf707032",
    "core/block_validator.go": "02a79fff9ba16fbc953495095c4b4c251aa250f9b27fd5a3961023f57c823c9f",
    "core/rawdb/accessors_chain.go": "bb8ac0534f19fbb9c3d337e29966b8303afbefbcd48cada94c51f929f231b7c5",
    "core/types/receipt.go": "62e98f2ac5bef9a2a53413b404585d75bc5a9a1e9fa9b7a1877c36efdf0dcda1",
    "core/ghosttree/headerfields.go": "231a251790ba1694f891577e55205fa940cd765678e688b5f5e723080e530a13",
    "consensus/ghostrules/reward.go": "1ed95f281af3d167920de97ee21ec6ca0695e6429c7470549885474ee0ad09b3",
    "consensus/randomx/consensus.go": "0d05c15b9ed4ca6e15e95ef163830803c41e908c643a145b19417c5e3beaf045",
    "params/ghost/testnet.go": "dac348cfb964872a8dc7d06ecb41575e46bfb86016e404db931f4d3214e16ef8"
}


def number(x, width=256):
    require(type(x) is int and 0 <= x < 1 << width, "Expected unsigned observation")
    return str(x)


def decimal(text, width=256):
    require(isinstance(text, str) and text.isascii() and text.isdecimal(), "Expected decimal")
    return number(int(text), width)


def vector(xs):
    return "[" + ",".join(xs) + "]"


def render(data):
    keys = [decimal(a, 160) for a in data["Keys"]]
    require(len(keys) == len(set(keys)) == 4, "Expected four distinct accounts")
    require(data["Genesis"] == "0x7c89bbc7eaa62e1924c31cad47fa0d00228bd1c88af64a720ce7882e2783605f",
            "Review the test network genesis")
    events = data["Events"]
    require(len(events) == 8, "Expected two paths with one common block")
    heights = {0: 0}
    fields = ["Height", "Difficulty", "ParentWork", "PriorWork", "StoredWork", "Base", "Limit", "Gas"]
    lines = ["-- Generated from the two reopened stores by project.py.",
             "import SettlementWitness", "", "namespace Ghost.BlockSettlement.Sample", "",
             "open Ghost.Opening (Holder)", ""]
    for i, a in enumerate(keys):
        lines.append(f"def key{i} : Holder := {a}")
    lines += ["def keys := [key0,key1,key2,key3]", ""]

    def account(i):
        require(type(i) is int and 0 <= i < len(keys), "Invalid holder")
        return f"key{i}"

    for i, e in enumerate(events, 1):
        require(e["Label"] == i, "Unexpected block label")
        values = [i, e["Parent"], e["Prior"], heights[e["Prior"]], e["Head"]]
        heights[i] = e["Height"]
        base = number(e["Base"], 64)
        calls = []
        for move in e["Step"]["Moves"] or []:
            args = [account(move[k]) for k in ["From", "To"]]
            args += [number(move[k], 64) for k in ["Value", "Limit", "Tip", "Room"]]
            calls.append("plain " + " ".join(args + [base]))
        charges = vector([number(x, 64) for x in e["Charges"] or []])
        accounts, head = [vector([decimal(x) for x in e[k]]) for k in ["Balances", "HeadBalances"]]
        args = ",".join(number(x, 64) for x in values + [e[k] for k in fields])
        rows = ",\n     ".join(calls)
        lines += [f"def row{i} : Event :=", f"  ⟨{args},{account(e['Step']['Miner'])},",
                  f"    [{rows}],", f"    {charges},", f"    {accounts},", f"    {head}⟩", ""]
    lines += ["def heads : List (List Nat) :=", "  " + vector(
        vector(number(v, 64) for v in e["Heads"]) for e in events), ""]
    return "\n".join(lines + ["end Ghost.BlockSettlement.Sample", ""])


def main(node, work):
    for name, digest in PINS.items():
        require(sha256((node / name).read_bytes()).hexdigest() == digest,
                f"Review the changed settlement input {name}")
    work.mkdir(parents=True)
    target = node / "core/zz_verified_settlement_test.go"
    require(not target.exists(), "A settlement overlay already exists")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(target): str(HERE / "record_test.go")}}))
    path = work / "trace.json"
    subprocess.run([
        "go", "test", "-mod=readonly", "-p=1", "-count=1", "-overlay", overlay,
        "-run", "^TestSettlementRows$", "-v", "./core",
    ], cwd=node, env={**os.environ, "GOTOOLCHAIN": "local", "SETTLEMENT_ROWS": str(path)},
        check=True)
    require(path.is_file(), "Missing native reorganization trace")
    rows = render(json.loads(path.read_text()))
    (work / "SettlementEvents.lean").write_text(rows)
    require(rows == (HERE / "SettlementEvents.lean").read_text(),
            "Review the changed import, receipt, work, head or balance observations")
    print("Compared eight insertions, eleven account transfers and all reopened heads on two stores.")


if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
