"""Check node, client and browser fee decisions on the same parent links."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PINS = {
    "client/src/fees.rs": "0283dd4e26cc518ee7edb91f833d1563883034a80b473689f526678d65b754ce",
    "client/src/commit.rs": "c991cec46833ec008739aa9ff03dc1fed3eb96e994723f87ea95a7e12447bb6b",
    "client/src/data/wire.rs": "95a423e4812d8786d4e4211f78e6486c22d789839a30255cb3526f68f6a4e853",
    "client/src/spend.rs": "866af97d169d2bc525d7010e0dc9b68234b2ee7a22a37d39fd5c4deca5daffa0",
    "proofs/src/stark.rs": "0260e57437dbb08b915dbed4a067a11431fdd31568390ad2b4f10c0f4a21e295",
    "webapp/src/chain.mjs": "0883e79e3e99020c510a07f83cbc58ae1d0afa266e8cba1cba24843c32663399",
}
NODE_PINS = {
    "core/ghostpriv/reveal.go": "650c1e28bfab5bbc826cc8ccddb50ac16fde5669470f1935de00cd5fa7f62aa7",
    "core/ghostpriv/ghostpriv.go": "db4ff21d2b747360f52b8b16f7b30394457f537cc4899a758000b74ffcdd07cf",
    "consensus/misc/eip1559/eip1559.go": "0537368902405137ce0a08c3b96ed07e03c3a9ac581e775896cd2d548635f908",
    "params/types/coregeth/chain_config_configurator.go": "f6293d924f0de3397d34820f743cedb0b7eb51ace1721f0d5c8ef75ff1767704",
    "params/ghost/testnet.go": "dac348cfb964872a8dc7d06ecb41575e46bfb86016e404db931f4d3214e16ef8",
    "params/ghost/internalnet.go": "dd60ebf403086820fbe6f6fd5cb9c76841882a27916151033af0de83b6fa732f",
}


def read(path, version):
    data = path.read_bytes()
    if sha256(data).hexdigest() != version:
        raise SystemExit(f"Review fee projection for {path.name}")
    return data.decode()


def between(source, start, end):
    i = source.index(start)
    return source[i:source.index(end, i)]


def compare(work):
    client = {name: read(ROOT / name, digest) for name, digest in PINS.items()}
    fees = client["client/src/fees.rs"]
    const = between(client["proofs/src/stark.rs"], "pub const PROOF_FIELD_BYTES:", ";") + ";"
    sections = [
        "use core::fmt;",
        between(client["client/src/commit.rs"], "pub const V_MAX:", "/// The optional rule of a commitment"),
        const, "const NOTE_BYTES: usize = 380;\nconst LOOKUP_TAG_BYTES: usize = 16;",
        between(client["client/src/spend.rs"], "const PROOF_START:", "/// The intended public payment"),
        "mod data {\nuse super::PROOF_FIELD_BYTES;",
        between(client["client/src/data/wire.rs"], "const PROOF_START:", "impl From<FeeError>"),
        "}\nuse data::DATA_REVEAL_GAS;",
        between(fees, "#[derive(Debug", "#[cfg(test)]"),
        (HERE / "client.rs").read_text(),
    ]
    (work / "fees.rs").write_text("\n".join(sections))
    subprocess.run(["rustc", "--edition=2024", "-Dwarnings", "-C", "overflow-checks=yes",
                    "fees.rs", "-o", "fees"], cwd=work, check=True)
    subprocess.run([work / "fees"], cwd=work, check=True)
    subprocess.run(["node", HERE / "browser.mjs", work / "prices"], check=True)


def record(work):
    rows = (work / "prices").read_text().splitlines()
    if len(rows) != 4914:
        raise SystemExit("Expected 4,914 candidate fee decisions")
    # For each height keep all six decisions from one parent. Cycle
    # through growth, rounding, plateau and contraction with different bases.
    groups = []
    heights = sorted({int(line.split()[0]) for line in rows})
    for i, number in enumerate(heights):
        cases = [line for line in rows if int(line.split()[0]) == number]
        first = (7 * ((5 * i + 2) % 9) + ((5 * i + 1) % 7)) * 6
        for case in cases[first:first+6]:
            h, limit, used, base, child, cur, prev, gas, quote, paid, ok, reads = case.split()
            groups.append(f"  ⟨{h},⟨{limit},{used},{base}⟩,{child},{cur},{prev},"
                          f"{gas},{quote},{paid},{ok},{reads}⟩")
    output = """-- A selection of node observations with the corresponding client inputs.
import NextPrice

namespace Ghost.Quote

structure Case where
  height : Nat
  parent : Parent
  price : Nat
  cur : Nat
  prev : Nat
  gas : Nat
  quote : Nat
  paid : Nat
  accepted : Bool
  reads : Nat

def rows : List Case := [
""" + ",\n".join(groups) + "]\n\nend Ghost.Quote\n"
    (work / "PriceRows.lean").write_text(output)


def project(node, work):
    for name, digest in NODE_PINS.items():
        read(node / name, digest)
    work.mkdir()
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {
        str(node / "core/ghostpriv/quote_comparison_test.go"): str(HERE / "record_test.go"),
    }}))
    result = subprocess.run([
        "go", "test", "-mod=readonly", "-count=1", "-overlay", overlay,
        "-v", "-run", "^TestWalletPrices$", "./core/ghostpriv"
    ], cwd=node, env={**os.environ, "GHOST_FEE_COMPARISON": str(work / "prices")},
        stdout=subprocess.PIPE, text=True, check=False)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    if result.stdout.count("--- PASS: TestWalletPrices (") != 1:
        raise SystemExit("Missing node fee comparison")
    compare(work)
    record(work)
    if (work / "PriceRows.lean").read_bytes() != (HERE / "PriceRows.lean").read_bytes():
        raise SystemExit("Changed header or fee observations")


if __name__ == "__main__":
    project(*(Path(s).resolve() for s in sys.argv[1:]))
