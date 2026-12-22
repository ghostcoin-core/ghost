"""Compare the submission decision with the browser and the payment adapter."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PINS = {
    "webapp/src/chain.mjs": "0883e79e3e99020c510a07f83cbc58ae1d0afa266e8cba1cba24843c32663399",
    "webapp/src/flow.mjs": "c2757002650fb46ad9a11e115ddeefaefe7bae5c14483bdeac9fd207392519fc",
    "webapp/src/bytes.mjs": "5c21744ded5b273400e76e8eab85b14e3599ace28ef9461ceddc7998f9d1744d",
    "webapp/src/header.mjs": "20d3273d529c424b0ba08a9e3f4feb56e6278bcbf20110933176ea78bac87e80",
    "webapp/src/wallet-connect.mjs": "4cb6be790233218da6618b0378a02a06afbba5710399bad1c225a1e902b158ff",
    "webapp/wasm/src/lib.rs": "89bb884d95496e0594447528a23b79405be974eb73ac3b597065042cbb098ee2",
    "client/src/account.rs": "1a293d78457206a2977cfd20b558971b174dc5fa6c506765fe20adb87b151227",
    "client/src/commit.rs": "c991cec46833ec008739aa9ff03dc1fed3eb96e994723f87ea95a7e12447bb6b",
}


def between(source, start, end):
    i = source.index(start)
    return source[i:source.index(end, i)]


def project(work):
    files = {}
    for name, digest in PINS.items():
        data = (ROOT / name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise SystemExit(f"Review wallet submission mapping for {name}")
        files[name] = data.decode()
    work.mkdir()
    flow = files["webapp/src/flow.mjs"]
    functions = "\n".join(
        between(flow, "  " + name, "\n  }\n") + "\n  }\n" for name in
        ("function stopAsking(", "async function sendFromWallet("))
    harness = (HERE / "capture.mjs").read_text()
    base = (ROOT / "webapp/src").as_uri()
    harness = harness.replace('from "./', f'from "{base}/')
    (work / "drive.mjs").write_text(harness.replace("  // EXTRACTED", functions))
    subprocess.run(["node", "drive.mjs"], cwd=work, check=True)
    for name in ("Caps.lean", "SubmissionRows.lean"):
        if (work / name).read_bytes() != (HERE / name).read_bytes():
            raise SystemExit(f"Changed limits or observations in {name}")

    # Compile the two public field comparisons with a typed verifier result
    # supplied by the fixture. The signatures themselves are out of scope.
    client = files["client/src/commit.rs"]
    wasm = files["webapp/wasm/src/lib.rs"]
    account = files["client/src/account.rs"]
    body = between(wasm, 'pub extern "C" fn ghost_verify_commit_payment(', "\n    })")
    checks = between(body, "        if expected.to.is_none()", "        let checked = verify_envelope")
    if body.count("verify_envelope(input.rest(), expected.chain_id, &genesis)") != 1:
        raise SystemExit("Review the payment verifier inputs")
    checks += body[body.index("        if checked.sender != sender"):]
    adapter = (HERE / "fields.rs").read_text()
    sections = [
        "use core::fmt;",
        between(client, "pub const V_MAX:", "/// The optional rule of a commitment"),
        between(account, "/// One entry of an EIP-2930 access list.", "impl AccountTx {"),
        between(account, "pub struct VerifiedAccountTx {", "/// Decodes an envelope strictly"),
        adapter.replace("// FIELD CHECKS", checks),
    ]
    (work / "fields.rs").write_text("\n".join(sections))
    subprocess.run(["rustc", "--edition=2024", "-C", "overflow-checks=yes",
                    "-Dwarnings", "fields.rs", "-o", "fields"], cwd=work, check=True)
    subprocess.run([work / "fields"], cwd=work, check=True)


if __name__ == "__main__":
    project(Path(sys.argv[1]).resolve())
