"""Compile the native public Partial and Full choices with supplied proof results."""

from hashlib import sha256
from pathlib import Path
import os
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CLIENT = HERE.parents[2] / "client/src"
PROOFS = HERE.parents[1] / "src"
ENCODING = runpy.run_path(str(HERE.parent / "revealencoding/project.py"))
BRIDGE = runpy.run_path(str(HERE.parent / "check-openings.py"))
require = BRIDGE["require"]


CLAIM = runpy.run_path(str(HERE.parent / "claim/project.py"))
RECOVERY = runpy.run_path(str(HERE.parent / "coinrecovery/project.py"))


CONTROLS = runpy.run_path(str(HERE / "controls.py"))
CHANGES, RESIDUAL = CONTROLS["CHANGES"], CONTROLS["RESIDUAL"]
SOURCE = "6c6553367d9564857294b8215d0950f4f978d4e9cc06d25a5b42fe3c3b2073a1"
PINS = {
    "ExtractedPayment.lean": "84ecd6200355550082f9c790fe51048350f90e6521ac5e6e8f13893b9b7c6ded",
    "ObservedPayment.lean": "7fcb75e377852c3216bcb7f3a04e88691f19d9559ba43d8d7282d0003c3384f5",
}


def digest(text):
    return sha256(text.encode()).hexdigest()


def source_digest(parts):
    return digest("".join(f"{name}\0{text}\0" for name, text in sorted(parts.items())))


def replace(text, old, new):
    require(text.count(old) == 1, f"Review occurrence of {old}")
    return text.replace(old, new)


def cut(text, start, stop):
    i = text.index(start)
    return text[i:text.index(stop, i)]


def item(text, start):
    end = "\n" + start[:len(start)-len(start.lstrip())] + "}"
    return cut(text, start, end) + end


def line(text, key):
    return cut(text, "pub const " + key + ":", "\n")


def public_functions(spend, reveal):
    # Only the two public payment branches. The key-based opening,
    # note, tag and proving operations each become supplied observations.
    create = item(spend, "    pub fn prove_coin_reveal<")
    public = cut(create, "        let CoinSpendTerms {", "        let opening = key")
    check = cut(create, "            .map_err(|_| CoinSpendError::Rule)", "            CoinSpend::Claim {")
    choices = cut(create, "        let (_, input)", "        let mut randomness")
    dispatch = cut(create, "        let result = match action", "            CoinSpend::Claim {")
    dispatch = replace(dispatch, "&params, key, &input, &choices, amount, rng, randomness",
                        "&params, &input, &choices, amount, supplied")
    dispatch = replace(dispatch, "&params, key, &input, &choices, rng, randomness",
                        "&params, &input, &choices, supplied")
    finish = create[create.index("        let built = result.map_err"):]
    functions = [
        "    fn public_payment(&self, current: &ProvenChain, terms: CoinSpendTerms, supplied: &Supply)",
        "        -> Result<BuiltCoinReveal, CoinSpendError> {",
        public + "        let opening = supplied.open()\n" + check + "        };",
        '        event(".owned");\n' + choices + dispatch + "        };",
        finish,
        "}",
    ]
    for name, extra in (("partial_reveal", "out: Amount, "), ("full_reveal", "")):
        body = item(reveal, "pub fn " + name + "<")
        body = body[body.index("    let "):]
        body = replace(body, "build(params, key, coin, terms, out, key, number, rng, zk_randomness)",
                       "build(params, coin, terms, out, number, supplied)")
        functions += [
            f"fn {name}(params: &ChainParams, coin: &OwnedCoin, terms: &RevealTerms,",
            f"    {extra}supplied: &Supply) -> Result<BuiltReveal, RevealError> {{",
            body,
        ]
    builder = item(reveal, "fn build<")
    functions += [
        item(reveal, "fn next_number("),
        "fn build(params: &ChainParams, coin: &OwnedCoin, terms: &RevealTerms, out: Amount,",
        "    number: u64, supplied: &Supply) -> Result<BuiltReveal, RevealError> {",
        cut(builder, "    if params.version", "\n    // Only a coin"),
        "    let remainder_note = supplied.note;",
        cut(builder, "    let request = CoinRevealV2Request {", "        // The remainder's lookup tag")
        + "        remainder_tag: supplied.tag,\n    };",
        "    supplied.respond(params, request, left, number)",
        "}",
    ]
    return "\n".join(functions)


def source():
    recovery = RECOVERY["pinned"]()
    spend = (CLIENT / "spend.rs").read_text()
    reveal = (CLIENT / "reveal.rs").read_text()
    for name, text in (("spend", spend), ("reveal", reveal)):
        require(digest(text) == CLAIM["PINS"]["client/src/" + name + ".rs"], f"Review {name} mapping")
    commit = recovery["client/src/commit.rs"]
    production = ENCODING["production"]()
    require(digest(production) == ENCODING["PIN"], "Review the shared encoder")

    choices = cut(spend, "pub enum CoinSpend<'a> {", "    /// Move all value")
    action = item(spend, "pub struct CoinSpendTerms<'a> {")
    payment = "\n".join((
        line(commit, "V_MAX"),
        line(recovery["client/src/lookup.rs"], "ZERO_TAG"),
        line((PROOFS / "binding.rs").read_text(), "PROTOCOL_VERSION_2"),
        line(reveal, "REVEAL_VERSION"),
        replace(choices, "<'a>", "") + "}",
        action.replace("<'a>", ""),
        item(reveal, "pub struct RevealTerms {"),
        item((PROOFS / "reveal_v2.rs").read_text(), "pub struct CoinRevealV2Request {"),
        item(reveal, "pub fn reveal_params("),
        "impl Amount {",
        item(commit, "    pub const fn new(wei:"),
        "}",
        "impl FoundCoin {",
        item(recovery["client/src/restore.rs"], "    pub fn next_number("),
        "}",
        "impl ProvenChain {",
        item(spend, "    pub fn coin_reveal_fee("),
        "}",
        "impl RecoveredCoin {",
        item(recovery["client/src/restore/coins.rs"], "    pub fn owned_at("),
        public_functions(spend, reveal),
        "",
    ))
    require(all(token not in payment for token in ("key_bytes", "PhantomKey", "backup", "randomness")),
            "Review public payment boundary")
    support = (HERE.parent / "revealencoding/driver.rs").read_text().split("// Construct a second frame", 1)[0]
    for old, new in (
        ("struct Field(Word);", "#[derive(PartialEq,Eq)]\nstruct Field(Word);"),
        ("struct BuiltReveal {", "struct BuiltReveal {\n    remainder: Remainder,"),
        ("pub struct FoundCoin {", "pub struct FoundCoin {\n    amount: Amount,\n    number: u64,"),
        ("pub struct RecoveredCoin {", "pub struct RecoveredCoin {\n    path: Option<Box<u8>>,"),
        ("pub enum CoinSpendError {",
         "pub enum CoinSpendError {\n    Rule, WrongKey, ReservedField, FeeLimit, Amount, Recipient,\n"
         "    Reveal(RevealError),"),
        ('        let amount = requested.expect("an explicit request").to_be_bytes();',
         '        let Some(n) = requested else {\n'
         '            assert_eq!(class, "coin");\n'
         '            event(".price");\n'
         '            return current.quote;\n'
         '        };\n'
         '        let amount = n.to_be_bytes();'),
    ):
        support = replace(support, old, new)
    return {"production.rs": production, "payment.rs": payment, "main.rs": support + (HERE / "driver.rs").read_text()}


def stage(work, parts):
    work.mkdir()
    for name, text in parts.items():
        (work / name).write_text(text)


def extractor(work):
    root = work / "parser"
    (root / "src").mkdir(parents=True)
    lock = runpy.run_path(str(HERE.parent / "codeproofs/project.py"))["build_extractor_lockfile"]()
    (root / "Cargo.lock").write_text(lock.replace("codeproofs-extract-rust", "coin-admission"))
    (root / "Cargo.toml").write_text(
        '[package]\nname = "coin-admission"\nversion = "0.1.0"\nedition = "2024"\npublish = false\n\n'
        '[workspace]\n\n[dependencies]\nsyn = { version = "=2.0.119", '
        'features = ["full", "extra-traits"] }\n'
    )
    shutil.copyfile(HERE / "extract.rs", root / "src/main.rs")
    subprocess.run(["cargo", "build", "--offline", "--locked", "--quiet", "--target-dir", str(root / "target")],
                   cwd=root, env={**os.environ, "CARGO_BUILD_JOBS": "2"}, check=True)
    return root / "target/debug/coin-admission"


def run(work, *args):
    return subprocess.run(args, cwd=work, check=True, text=True, stdout=subprocess.PIPE).stdout


def observe(work):
    run(work, "rustc", "--edition=2024", "-Dwarnings", "main.rs", "-o", "observe")
    return run(work, work / "observe")


def compare(work, tool):
    (work / "ExtractedPayment.lean").write_text(run(work, tool))
    (work / "ObservedPayment.lean").write_text(observe(work))


def pinned(work, name):
    text = (work / name).read_text()
    require(digest(text) == PINS[name], f"Review changed {name}")
    return text


def changes(work, parts, tool=None):
    result = pinned(work, "ExtractedPayment.lean")
    observed = pinned(work, "ObservedPayment.lean")
    for label, before, after, original, replacement, _ in CHANGES:
        sub = work / label
        point = replace(parts["payment.rs"], before, after)
        sample = {**parts, "payment.rs": point}
        if tool:
            stage(sub, sample)
            compare(sub, tool)
        for name, text in sample.items():
            require((sub / name).read_text() == text, f"Changed {label} input {name}")
        require((sub / "ExtractedPayment.lean").read_text() == replace(result, original, replacement),
                f"Review translated {label} change")
        require((sub / "ObservedPayment.lean").read_text() != observed, f"Missing compiled {label} change")
    for label, before, after in RESIDUAL:
        sub = work / label
        sample = {**parts, "production.rs": replace(parts["production.rs"], before, after)}
        if tool:
            stage(sub, sample)
            (sub / "ExtractedPayment.lean").write_text(run(sub, tool))
        require((sub / "production.rs").read_text() == sample["production.rs"], f"Review residual {label} source")
        require((sub / "ExtractedPayment.lean").read_text() == result, f"Review residual {label} rule")
        require(source_digest(sample) != SOURCE, f"Uncaught residual {label} change")


def project(work):
    parts = source()
    require(source_digest(parts) == SOURCE, "Review admission guards, parameters or native fixtures")
    stage(work, parts)
    tool = extractor(work)
    compare(work, tool)
    for name in PINS:
        pinned(work, name)
    print("Recorded 66 native payment decisions and 7 amount words.", flush=True)
    changes(work, parts, tool)
    print(f"Verified {len(CHANGES)} translated and compiled admission edits and {len(RESIDUAL)} residual changes.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: project.py WORK")
    project(Path(sys.argv[1]).resolve())
