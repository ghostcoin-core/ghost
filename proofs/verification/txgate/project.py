"""Project and record transaction gate, scheme and precompile behavior from the selected node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PINS = {
    "core/types/transaction.go": "281c5260f45dc163731c0f1afcd2e1a01416663b87c7b6ef7ce6735ed8057e7c",
    "core/types/tx_ghost_account.go": "4a708a70db2062081d11f96f961d9cca670131ebfd5d953b7cb950ccaae3e099",
    "core/types/tx_ghost_private.go": "5c244e7613c101c2dc45fde9af6b2deb922ad06241ddd88972ef4f9d1f5a7974",
    "core/types/tx_ghost_policy.go": "284acf2fc904deada415df5db91bef67d98699ba50b1441c4cf3cc76a417d212",
    "core/types/tx_ghost_action.go": "3f2ee91865ea187ab5e6a7269bacbe03433722860f5aa15162a0c70e3f391e23",
    "core/types/tx_ghost_bundle.go": "05a356655df43c25d63a1e5e9b3a5a7b40bdc12f398bf8ddedaead0234377646",
    "core/types/tx_ghost_public_root.go": "d725896c2eb9a00b9cbef0cbc297438d6e90d23054ffba95036801bbf378a451",
    "core/types/tx_ghost_direct_reveal.go": "aa7647f11587e676adebafb3b15df0ae435bc7718a61f00f8888f65e55c06642",
    "core/types/transaction_signing.go": "c26e8c95378ad20165ac69fc6adb856b61eaaede3db5e8e0f7d3a53260e25154",
    "core/state_processor.go": "afbd94b0219c572922f127ee02950ba4d5a9f0a2c00c53a5939a0a3643806b34",
    "core/state_transition.go": "6255657bf74863885670a4217d1cd266d642a20076c617f056f6ff77cf707032",
    "core/ghostpriv/ghostpriv.go": "db4ff21d2b747360f52b8b16f7b30394457f537cc4899a758000b74ffcdd07cf",
    "core/ghostpriv/reveal.go": "650c1e28bfab5bbc826cc8ccddb50ac16fde5669470f1935de00cd5fa7f62aa7",
    "core/ghostpriv/preimage.go": "8046ea6af2fbdd04b81fa0868efed5b037a6f8eada882affa1c8a6cdc10db704",
    "core/ghostpriv/policy_action.go": "b9de05c1c581a762cf1b9b30740d3cbd635357b85b2816d8e0e3abc838cd934c",
    "core/ghostpriv/publicroot.go": "5ce59723bcddfb381835c0a60bc42cc18343d89c57fa5a0547c50f7170f1a467",
    "core/ghosttree/lookup.go": "aabeee3101f4a43bd398147395cc05bc9d8fca862e240340ebac99dbbff64fcd",
    "core/ghosttree/pages.go": "6547095630617eb764ae6636eaf749ac3e1bf8cb5444ceffd8b33c77f6d48f2d",
    "core/vm/evm.go": "dc1c25deba360d05da65c36eb8a6f96144db1a10a4370b95a63b8af08d4775d6",
    "core/vm/interpreter.go": "b21bc63a8c311f06af50af1f5f1c2c74eaa070767134907b05ee0feaacfdd79e",
    "core/vm/opcodes.go": "bf4601b9d06d093b3baefafb3ff9216f46f29c8dbd5280142581640f96d31a90",
    "core/vm/contracts.go": "c032ac8327a23bc4cd12efe5bcd501266da49672c2414a247e4732cc061a3d15",
    "core/vm/contracts_ghost.go": "517935e05c8bb2efd305c7a9805e4d736eb28bdb3507df1548e5346907776636",
    "core/vm/statement_checker.go": "898b57ebcfefbb73854c93fab6482c64b64115267a147251f9271962e69d773c",
    "core/vm/frozen_policy.go": "904f42a71413dfaf2772cd048096146c445cbef966282a352a825b8d59a72f54",
    "params/ghost/accounttx.go": "12debc4b450f9ebac8e53fcdc66424575898d65004be3c9f431b75dca4d1317c",
    "params/ghost/policy.go": "04c49d7dd0ec2dfd82eb4f0c818ae761353ffa787b7147852a6aeed7a34ca334",
    "params/ghost/privaccounts.go": "cb2ebd85515b943d94d279374967e9681bd7201eb6fc810dc60e2bbf5132f9f7",
    "params/ghost/proofadmit.go": "1bd85a899e4d31821ba366d8fd9bd57973ef3f6ef038f2420e5b137bbf8e3d3a",
}


def project_selector(exe, node, work):
    """Project selection from VM syntax and exercise the mapping on scratch copies."""
    contract, vm = "core/vm/contracts.go", "core/vm/evm.go"
    selected = subprocess.run([exe, node, "--selector"], check=True, stdout=subprocess.PIPE).stdout
    layout = work / "SelectorLayout.lean"
    layout.write_bytes(selected)
    if selected != (HERE / layout.name).read_bytes():
        raise SystemExit("Review the precompile selector projection")
    controls = (
        (contract, "maps.Clone(basePrecompiledContracts)", "basePrecompiledContracts", None),
        (contract, "precompileds[a] = p", "precompileds[a] = nil", None),
        (vm, "p, ok := basePrecompiledContracts[addr]", "p, ok := basePrecompiledContracts[a]", None),
        (vm, "if a == addr {", "if a != addr {", None),
        (vm, "p, ok = c, true", "p, ok = c, false", None),
        (vm, "addresses = append(addresses, k)", "addresses = append(addresses, k, k)", None),
        (contract, "config.GetEIP198Transition", "config.GetEIP152Transition", "[152] ++ (if answer 152"),
        (contract, "config.GetEIP2565Transition", "config.GetEIP198Transition", ".modExp (answer 198)"),
        (contract, "add(common.BytesToAddress([]byte{9})", "add(common.BytesToAddress([]byte{8})",
         "[(8, .blake)]"),
    )
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        scratch = Path(tmp)
        for rel in (contract, vm):
            (scratch / rel).parent.mkdir(exist_ok=True, parents=True)
            (scratch / rel).write_bytes((node / rel).read_bytes())
        for rel, old, new, changed in controls:
            src = (node / rel).read_text()
            if src.count(old) != 1:
                raise SystemExit(f"Review selector source control for {old!r}")
            (scratch / rel).write_text(src.replace(old, new))
            result = subprocess.run([exe, scratch, "--selector"], capture_output=True)
            (scratch / rel).write_text(src)
            if changed is None:
                if result.returncode != 2 or b"unexpected selector AST:" not in result.stderr:
                    raise SystemExit(f"Selector accepted {new!r}")
            elif result.returncode or changed.encode() not in result.stdout or result.stdout == selected:
                raise SystemExit(f"Selector projection missed {new!r}")
    print(f"Detected {len(controls)} precompile selector source changes.")


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the transaction gate mapping for {name}")
    work.mkdir(parents=True, exist_ok=True)
    layout = work / "TxGateLayout.lean"
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        exe = Path(tmp) / "extract"
        subprocess.run(["go", "build", "-o", exe, HERE / "project.go"], check=True,
                       env={**os.environ, "GO111MODULE": "off", "GOPROXY": "off"})
        with layout.open("wb") as out:
            subprocess.run([exe, node], check=True, stdout=out)
        project_selector(exe, node, work)
    if layout.read_bytes() != (HERE / layout.name).read_bytes():
        raise SystemExit("Transaction gate layout or AST checks changed")
    dst = node / "core/vm/txgate_record_test.go"
    selector = node / "core/vm/txgate_selector_test.go"
    if dst.exists() or selector.exists():
        raise SystemExit("Transaction gate overlay already present")
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {
        str(dst): str(HERE / "record_test.go"), str(selector): str(HERE / "selector_test.go"),
    }}))
    choices = work / "SelectorRows.lean"
    rows = work / "TxGateRows.lean"
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-overlay", str(overlay),
        "-v", "-run", "^Test(TxGate|PrecompileSelector)Record$", "./core/vm"
    ], cwd=node, env={**os.environ, "GHOST_TXGATE_RECORD": str(rows), "GHOST_SELECTOR_ROWS": str(choices)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestTxGateRecord (") != 1:
        raise SystemExit("Expected exactly one transaction gate recording test")
    if result.stdout.count("--- PASS: TestPrecompileSelectorRecord (") != 1:
        raise SystemExit("Expected exactly one precompile selector test")
    if choices.read_bytes() != (HERE / choices.name).read_bytes():
        raise SystemExit("Precompile selector observations changed")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Transaction gate live observations changed")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
