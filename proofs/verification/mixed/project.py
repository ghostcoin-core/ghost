"""Check the retained marker routes recorded by the selected node."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PINS = {
    "core/state_processor.go": "afbd94b0219c572922f127ee02950ba4d5a9f0a2c00c53a5939a0a3643806b34",
    "core/policy_action.go": "87d95adc01702ff17a541ec43287cf3a0fd976aaa2ec2665911306375e4dc154",
    "core/ghostpriv/bundle.go": "5c0a1ba2284a072cf2ab959d7c1ac59c65381edddfc518a5b8ac4e7728009300",
    "core/ghostpriv/reveal.go": "650c1e28bfab5bbc826cc8ccddb50ac16fde5669470f1935de00cd5fa7f62aa7",
    "core/ghostpriv/policy_reveal.go": "e7bc761bc3d3a621b56c4f30cacf008324e902e9027dbad98a686deb890ae1e3",
    "core/ghostpriv/policy_action.go": "b9de05c1c581a762cf1b9b30740d3cbd635357b85b2816d8e0e3abc838cd934c",
    "core/ghostpriv/escrow.go": "38de2a909db3cf77d6a3b7b6c01b2328d7d8d48d0460935ecfb7658c13b37c14",
    "core/ghosttree/tree.go": "378aa64a3844e5730b9a62ad2e16511d0e52baa16a98add1e23f2e2c4f4965ae",
    "core/types/tx_ghost_private.go": "5c244e7613c101c2dc45fde9af6b2deb922ad06241ddd88972ef4f9d1f5a7974",
    "core/types/tx_ghost_policy.go": "284acf2fc904deada415df5db91bef67d98699ba50b1441c4cf3cc76a417d212",
    "core/types/tx_ghost_bundle.go": "05a356655df43c25d63a1e5e9b3a5a7b40bdc12f398bf8ddedaead0234377646",
    "core/types/tx_ghost_action.go": "3f2ee91865ea187ab5e6a7269bacbe03433722860f5aa15162a0c70e3f391e23",
    "core/ghostpriv/policy_reveal_test.go": "5183eca8208d0fbd7e5fa89fe4c2b9e4b9661c0526021196fc1356a473cab5b2",
    "core/ghostpriv/reveal_test.go": "603df3abd715914745368cd021da45ddba846cea6fd8df5b1ecb129bd45f7b8d",
    "core/ghostpriv/bundle_block_test.go": "1aea2f98e0faca5d845d3ab9efaf8fa9efe949401c05158720f4c9284aec72e1",
    "core/ghostpriv/data_reveal_test.go": "be30abf8153c1480979a8018f918ee9bcfbd4c4ac7ddaf3308cf35f3afd0379f",
    "core/ghostpriv/policy_action_test.go": "2f484dfa252927943aa35830801369dcfd45b175354b054108adaac5b260d18f",
    "core/ghostpriv/helpers_test.go": "7d07ed83f6d6836f07793b79b89d71deced8ba1fd6b267dd8e7cdddf038cd856",
}


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the mixed history mapping for {name}")
    work.mkdir()
    overlay = work / "overlay.json"
    dst = node / "core/ghostpriv/mixed_record_test.go"
    overlay.write_text(json.dumps({"Replace": {str(dst): str(HERE / "record_test.go")}}))
    rows = work / "MixedRows.lean"
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^TestMixedHistory$", "./core/ghostpriv"
    ], cwd=node, env={**os.environ, "GHOST_MIXED_RECORD": str(rows)},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestMixedHistory (") != 1:
        raise SystemExit("Expected exactly one mixed history test")
    if rows.read_bytes() != (HERE / rows.name).read_bytes():
        raise SystemExit("Mixed history observations changed")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
