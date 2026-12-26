"""Check both paths of the pinned Guard and isolated fee projections."""

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/gaspool.go": "85e39bf8101ab523d9c65845ffd11e2c74cab7ccddf03c70472243f0191e38d6",
    "core/chain_makers.go": "67c960bcacd274d6a705b92af779a50800dfad3359237950a6702c6bce3ed226",
    "core/ghostpriv/account_helper_test.go": "249df369eb2032ef781468503061b309b88bbf97cd452ada621a9c112d27adf0",
    "core/ghostpriv/commit.go": "d6a45b6d4fa2ba4176662ea9104af08f0ba0e608eb45271d08d681a7021ea958",
    "core/ghostpriv/escrow_block_test.go": "e82923ea74617ab534e6d8852944987e213cb1863f7442d7e1489c66140276c0",
    "core/ghostpriv/helpers_test.go": "7d07ed83f6d6836f07793b79b89d71deced8ba1fd6b267dd8e7cdddf038cd856",
    "core/ghostpriv/policy_action_test.go": "2f484dfa252927943aa35830801369dcfd45b175354b054108adaac5b260d18f",
    "core/vm/operations_acl.go": "73c8c8012af563845332169536aec08f3375b6be3048d888e754854508a44faa",
    "core/vm/frozen_policy_test.go": "feacd9438ebe26110c77f262a7c8a90382e7db7897513703d707c8a737ebe388",
    "core/vm/escrow_natives_test.go": "abcfc633bd64945e0063c7d82180dd338d850e427c661da8b70817d4a3f32a1c",
    "core/state/statedb.go": "9f1abd2db785386899d9cabbbd3d2bd4a51001d1d63ed4c6fff6fb09f04812c8",
    "params/ghost/policy.go": "04c49d7dd0ec2dfd82eb4f0c818ae761353ffa787b7147852a6aeed7a34ca334",
    "consensus/misc/eip1559/eip1559.go": "0537368902405137ce0a08c3b96ed07e03c3a9ac581e775896cd2d548635f908",
    "params/types/internal/vars_configurator.go": "e2377fbd2fcc2288258aafaf52d546d0d0c8db7476e0046236414b2826cdaee9",
    "core/state_transition.go": "6255657bf74863885670a4217d1cd266d642a20076c617f056f6ff77cf707032",
    "core/policy_action.go": "87d95adc01702ff17a541ec43287cf3a0fd976aaa2ec2665911306375e4dc154",
    "core/ghostpriv/escrow.go": "38de2a909db3cf77d6a3b7b6c01b2328d7d8d48d0460935ecfb7658c13b37c14",
    "core/vm/escrow_return_test.go": "a82e51d7aac3aae2bf76934865350b2a70e693409d3805da3a968e02d4ee512f",
    "core/types/tx_ghost_action.go": "3f2ee91865ea187ab5e6a7269bacbe03433722860f5aa15162a0c70e3f391e23",
    "params/ghost/gaslimit.go": "f30f16e47b083b8de477922e5837839b28651c104fe08a17154b654fbf43de41",
    "params/ghost/proofadmit.go": "1bd85a899e4d31821ba366d8fd9bd57973ef3f6ef038f2420e5b137bbf8e3d3a",
    "params/ghost/privaccounts.go": "cb2ebd85515b943d94d279374967e9681bd7201eb6fc810dc60e2bbf5132f9f7",
    "params/vars/protocol_params.go": "508450c5dc472d2485699a045ded55a259695db9c3176cd3129a2abcca0dd292",
    "core/vm/gas.go": "2ed9cf2455663193bb94497730a22501d66a3cbc58389cd3d04be4237d15025e",
    "core/vm/gas_table.go": "bf4ef2e04949d028b5ecaa8df0e1a210b11ad9e19298cfeb807837cf4ce29f47",
    "core/vm/evm.go": "dc1c25deba360d05da65c36eb8a6f96144db1a10a4370b95a63b8af08d4775d6",
    "core/vm/interpreter.go": "b21bc63a8c311f06af50af1f5f1c2c74eaa070767134907b05ee0feaacfdd79e",
    "core/vm/instructions.go": "133b3fd26eee6e388b5f676fb9be03bad3363c2e6e59ca69009a3099f091e3e4",
    "core/vm/escrow_natives.go": "0daa30555b7fe2dd08cef6d22c1511f87d4a7a2702ad4daf06343c90c64f6669",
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
    for module in ("Slot", "Projected", "Invariant", "Transition", "History", "Storage", "Balance", "Action"):
        obj = module + ".olean"
        shutil.copyfile(work.parent / obj, work / obj)
    vm = node / "core/vm"
    test = vm / "meter_record_test.go"
    storage = vm / "guard_charge_test.go"
    refund = node / "core" / "meter_refund_test.go"
    signed = node / "core" / "ghostpriv" / "meter_authorization_test.go"
    selection = signed.with_name("meter_selection_test.go")
    batch = signed.with_name("meter_indivisible_test.go")
    if any(p.exists() for p in (test, storage, refund, signed, selection, batch)):
        raise SystemExit("Guard meter overlay already present")
    original = vm / "escrow_natives.go"
    text = original.read_text()
    current = "EscrowRecommitGas     uint64 = 31_000"
    if text.count(current) != 1:
        raise SystemExit("Expected the current escrow charge")
    overlay = work / "overlay.json"
    approvals = [work / name for name in ("complete", "partial")]
    for charge in (31_000, 238_256, 240_000, 242_489, 253_000, 260_000):
        meter = work / "NativeCosts.lean"
        tests = ["GuardMeterBound", "ReturnNativeGas"]
        packages = ["./core/vm"]
        files = {str(test): str(HERE / "record_test.go")}
        if charge == 31_000:
            tests.extend(("GuardMeterRows", "GuardStoragePricing"))
            files[str(storage)] = str(HERE / "storage_test.go")
        else:
            # Only the disposable test build sees the proposed or boundary rate.
            copy = work / f"charge_{charge}.go"
            code = text.replace(current, current.replace("31_000", f"{charge:_}"))
            if charge == 260_000:
                # Only the ordinary invocation is repriced here. Compare
                # the complete Guard traces against the unchanged budget.
                old = "cost := escrowNativeGas(input)"
                if code.count(old) != 1:
                    raise SystemExit("Revisit the return charge lookup")
                code = code.replace(old, old + (
                    "\n\tif evm.RunningAction() != nil && len(input) >= 4 && "
                    "[4]byte(input[:4]) == EscrowRecommitSelector { cost = 31_000 }"))
                tests = ["GuardMeterRows", "ReturnNativeGas"]
                meter = work / "SplitCosts.lean"
            copy.write_text(code)
            files[str(original)] = str(copy)
        if charge == 253_000:
            for path, old, new in (
                ("core/ghostpriv/policy_action.go", "ActionCallGas uint64 = 250_000", "ActionCallGas uint64 = 265_000"),
                ("core/types/tx_ghost_action.go", "GhostPolicyActionGas = 23_311_536", "GhostPolicyActionGas = 23_326_536"),
            ):
                source = node / path
                code = source.read_text()
                if code.count(old) != 1:
                    raise SystemExit(f"Revisit the action budget in {path}")
                copy = work / source.name
                copy.write_text(code.replace(old, new))
                files[str(source)] = str(copy)
        if charge == 31_000:
            files[str(refund)] = str(HERE / "refund_test.go")
            packages.append("./core")
            files[str(selection)] = str(HERE / "selection_test.go")
            files[str(batch)] = str(HERE / "indivisible_test.go")
            tests.extend(("ReturnRefund", "RefundedPayments", "IndivisiblePayments"))
        if charge in (31_000, 260_000):
            files[str(signed)] = str(HERE / "authorization_test.go")
            packages.append("./core/ghostpriv")
            tests.append("SignedReturnBudget")
        overlay.write_text(json.dumps({"Replace": files}))
        data = subprocess.check_output(
            ["go", "test", "-mod=readonly", "-count=1", "-v", "-overlay", str(overlay),
             "-run", "^Test(" + "|".join(tests) + ")$", *packages], cwd=node, text=True,
            env=dict(os.environ, GHOST_GUARD_METER=str(meter),
                     GHOST_GUARD_TRIAL=str(work / "Resources.lean"),
                     GHOST_GUARD_STORAGE=str(work / "AccessRates.lean"),
                     GHOST_RETURN_ROWS=str(work),
                     GHOST_RETURN_CHARGE=str(charge),
                     GHOST_BATCH_ROWS=str(work / "BatchRows.lean"),
                     GHOST_PAYMENT_ROWS=str(work / "PaymentRows.lean"),
                     GHOST_REFUND_ROWS=str(work / "RefundRows.lean")))
        print(data, end="")
        for name in tests:
            if f"--- PASS: Test{name} (" not in data:
                raise SystemExit(f"Missing Guard result for {name}")
        if charge == 31_000:
            originals = [path.read_bytes() for path in approvals]
        elif charge == 260_000 and originals != [path.read_bytes() for path in approvals]:
            raise SystemExit("The trial changed the signed returns")
    split = (work / "SplitCosts.lean").read_text()
    normal = (work / "NativeCosts.lean").read_text()
    previous = "def recommit : Nat := 31000"
    trial = "def recommit : Nat := 260000"
    if normal.count(previous) != 1 or normal.replace(previous, trial) != split:
        raise SystemExit("A separate ordinary rate changed the Guard traces or action cost")
    storage_rates = work / "AccessRates.lean"
    full = trial.replace("recommit", "fullCharge")
    storage_rates.write_text(storage_rates.read_text().replace("end Ghost.Meter", f"{full}\n\nend Ghost.Meter"))
    for name in ("NativeCosts.lean", "Resources.lean", "AccessRates.lean"):
        if (work / name).read_bytes() != (HERE / name).read_bytes():
            raise SystemExit(f"Guard observations changed in {name}")


if __name__ == "__main__":
    project(*(Path(p).resolve() for p in sys.argv[1:]))
