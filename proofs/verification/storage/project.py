"""Regenerate the typed writer and temporary database observations."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PINS = {
    "core/blockchain.go": "4bc72e1ca822e66aaa32751521d91be3426e6808adc24c0d7f0b81e763e8ebd1",
    "core/blockchain_reader.go": "7f6725b691b6bebd0851731cf3e2f41d4b7e42357999270f41652d35436cfc6e",
    "core/state/statedb.go": "b47ac31dc6cc43484ada78c052a8e2fe39531b74cc949ec6437de995271fa5a7",
    "core/rawdb/accessors_chain.go": "28faf7c12e687ca73e1f9f4da9561fbfb4c53b0dd85a954420fb29021d7a7e01",
    "core/rawdb/accessors_state.go": "d3418bef7787a4ac11c3b2a74583aabcd1741d33020c4988e17b7fb6435f14eb",
    "core/rawdb/schema.go": "a078919b75e8b0679e5b329650d2e9a9c4fdd3f137df204aba33053a8deca193",
    "common/size.go": "88945ddf2b46dfe819a29fc46094dc1ce22838085ab8e6e85eb42be637beb093",
    "common/prque/prque.go": "53c77706673557d4556d5b044da8e7c7ec3f5e67df88e7024a03f7a05b7ce446",
    "common/prque/sstack.go": "e27cceb6058546ca836d7bc8d70f4d27082e669661789cdf70335a16f2d7d6b1",
    "ethdb/batch.go": "e4507e1524f6105de42a9a3260eca0e60884de4e85c5d6879d5f60933fbcc3b7",
    "triedb/database.go": "78026f53f6f5f50065dc893760f32f5def23a889f0107a451ad64f44e9feac8a",
    "triedb/pathdb/database.go": "f81beba86169395e86041e60f3e4a012a287a1cf160d73d8f76708a410bbf94b",
    "triedb/hashdb/database.go": "e6b433681e29926cb8e40f34f4e1c7a23fbfc2f7e026ee829033b0c6e3500d99",
    "log/root.go": "51e03569e364700856a3904ae4d1076f3d6aa9a660f9be9f263bcb5fe2101f05",
}


def project(node, work):
    for name, digest in PINS.items():
        if sha256((node / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Review the storage writer mapping for {name}")
    work.mkdir(parents=True, exist_ok=True)
    layout = work / "StorageLayout.lean"
    output = subprocess.check_output(["go", "run", "-mod=readonly", HERE / "project.go"], cwd=node)
    if output != (HERE / layout.name).read_bytes():
        raise SystemExit("Block batch, key layout or commit branches changed")
    layout.write_bytes(output)
    target = node / "core/storage_projection_test.go"
    if target.exists():
        raise SystemExit("Storage writer overlay already present")
    with TemporaryDirectory(dir=work) as tmp:
        overlay = Path(tmp) / "overlay.json"
        overlay.write_text(json.dumps({"Replace": {str(target): str(HERE / "record_test.go")}}))
        rows = Path(tmp) / "StorageRows.lean"
        result = subprocess.run([
            "go", "test", "-mod=readonly", "-count=1", "-v", "-overlay", overlay,
            "-run", "^TestStorageProjection$", "-timeout", "90s", "./core",
        ], cwd=node, env={**os.environ, "GHOST_STORAGE_ROWS": str(rows)},
            stdout=subprocess.PIPE, text=True, check=False)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        if result.stdout.count("--- PASS: TestStorageProjection (") != 1:
            raise SystemExit("Expected exactly one compiled storage test")
        if rows.read_bytes() != (HERE / rows.name).read_bytes():
            raise SystemExit("Compiled storage observations changed")
        (work / rows.name).write_bytes(rows.read_bytes())


if __name__ == "__main__":
    project(*(Path(arg).resolve() for arg in sys.argv[1:]))
