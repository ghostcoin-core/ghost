"""Check both paths of the pinned Guard and two isolated fee projections."""

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/vm/gas.go": "2ed9cf2455663193bb94497730a22501d66a3cbc58389cd3d04be4237d15025e",
    "core/vm/gas_table.go": "bf4ef2e04949d028b5ecaa8df0e1a210b11ad9e19298cfeb807837cf4ce29f47",
    "core/vm/evm.go": "b7120a2b152501fd557ab7191aaf9a1875dfa5b6cd38e7e920322d9c23081587",
    "core/vm/interpreter.go": "b21bc63a8c311f06af50af1f5f1c2c74eaa070767134907b05ee0feaacfdd79e",
    "core/vm/instructions.go": "133b3fd26eee6e388b5f676fb9be03bad3363c2e6e59ca69009a3099f091e3e4",
    "core/vm/escrow_natives.go": "63737f5ba3ae1787d38b1f81aa13fdd91f73900e3da0639a2fe91ee67ebb26db",
    "core/vm/escrow_budget_test.go": "523d6f8e60eb814ac90c374b16ad44c2fdc6d006fe60d178c9e625b4073a59bb",
    "core/vm/guard_test.go": "6ab6e2c703aec388875af85d5e5739dc0e59ba55237e1dec68228d7b756f6493",
    "core/ghostpriv/policy_action.go": "b9de05c1c581a762cf1b9b30740d3cbd635357b85b2816d8e0e3abc838cd934c",
}


def project(node, work):
    work.mkdir()
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the Guard gas projection for {name}")
    for module in ("Runtime", "Program", "Assembly"):
        obj = module + ".olean"
        shutil.copyfile(work.parent / "guard" / obj, work / obj)
    vm = node / "core/vm"
    test = vm / "meter_record_test.go"
    if test.exists():
        raise SystemExit("Guard meter overlay already present")
    original = vm / "escrow_natives.go"
    text = original.read_text()
    current = "EscrowRecommitGas     uint64 = 31_000"
    if text.count(current) != 1:
        raise SystemExit("Expected the current escrow charge")
    overlay = work / "overlay.json"
    for charge in (31_000, 238_256, 242_489):
        tests = ["GuardMeterBound"]
        files = {str(test): str(HERE / "record_test.go")}
        if charge == 31_000:
            tests.append("GuardMeterRows")
        else:
            # Only the disposable test build sees the proposed or boundary rate.
            copy = work / f"charge_{charge}.go"
            copy.write_text(text.replace(current, current.replace("31_000", f"{charge:_}")))
            files[str(original)] = str(copy)
        overlay.write_text(json.dumps({"Replace": files}))
        data = subprocess.check_output(
            ["go", "test", "-mod=readonly", "-count=1", "-v", "-overlay", str(overlay),
             "-run", "^Test(" + "|".join(tests) + ")$", "./core/vm"], cwd=node, text=True,
            env=dict(os.environ, GHOST_GUARD_METER=str(work / "NativeCosts.lean")))
        print(data, end="")
        for name in tests:
            if f"--- PASS: Test{name} (" not in data:
                raise SystemExit(f"Missing Guard result for {name}")
    if (work / "NativeCosts.lean").read_bytes() != (HERE / "NativeCosts.lean").read_bytes():
        raise SystemExit("Guard observations changed")


if __name__ == "__main__":
    project(*(Path(p).resolve() for p in sys.argv[1:]))
