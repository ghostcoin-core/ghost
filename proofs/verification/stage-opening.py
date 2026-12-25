"""Build projections in temporary copies. Leave both production crates untouched."""

from hashlib import sha256
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
VERIFIER = "88bb0c23f3ed753f556e16f56c5acee829457a09"
NODE_FILES = {
    "Cargo.toml": "6f8ca3aeb8ca86b03f3a55a2caaee8ca1df7cb7a9d72040e5933aefe1dc5cb73",
    "Cargo.lock": "fff6b283ec040474a93581e5c52e09d4186ae4c20842dc1dd0e96ea6dafac6f7",
    "ghost_data.h": "fbb9133c7fb933d7fb5e2d545a9c8db63a5dfb7340de78de80c104f9ce7818f4",
    "ghost_hold.h": "9d845b4b05c33793eafb4ae98159bebe0aa3c2983f9d981618ed1dce953a2265",
    "ghost_proofs.h": "579cffa01aa3786e99647f55163fd722899062f78bd714cb3ac405dc1ecef39e",
}
ADAPTER = "397dc287ee9c70ca873ff6543f360704928b872c2278643bb509111294902208"
PINNED_INPUTS = "88124ad3b77804bd85b1e3fbd21d47717312524151802582d9de383da50bb98c"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def decoder(source, constant, function):
    """Copy only the fixed size and the actual statement decoder from the pinned adapter."""
    start = source.index(f"pub const {constant}:")
    end = source.index("\n", start)
    first = source.index(f"pub fn {function}(")
    last = source.index("\n}", first) + 2
    return source[start:end] + "\n" + source[first:last] + "\n"


def stage(node, library, dest, pinned):
    dep = f'ghost-proofs = {{ git = "https://github.com/ghostcoin-core/ghost", rev = "{VERIFIER}" }}'
    crate = node / "ghostverifier"
    for name, expected in NODE_FILES.items():
        require(sha256((crate / name).read_bytes()).hexdigest() == expected, f"review the changed {name}")
    require((crate / "Cargo.toml").read_text().splitlines().count(dep) == 1, "unexpected library pin")
    adapter = (crate / "src/lib.rs").read_bytes()
    require(sha256(adapter).hexdigest() == ADAPTER, "review the changed Rust adapter")
    source = adapter.decode("utf-8")
    body = decoder(source, "DATA_REVEAL_BYTES", "data_reveal_from_bytes")
    body += decoder(source, "HOLD_CONTEXT_BYTES", "hold_context_from_bytes")

    dest.mkdir()
    for name in ("Cargo.lock", "Cargo.toml"):
        shutil.copyfile(library / name, dest / name)
    for name in ("src", "keys"):
        shutil.copytree(library / name, dest / name)
    # Hash exactly the copied files, including the lockfile, before the test
    # module is attached. A local source directory must match the same pin.
    if pinned:
        digest = sha256()
        for path in sorted(dest.rglob("*")):
            if path.is_file():
                digest.update(path.relative_to(dest).as_posix().encode() + b"\0" + sha256(path.read_bytes()).digest())
        require(digest.hexdigest() == PINNED_INPUTS, "unexpected pinned proof library")
    else:
        require(library.resolve() == HERE.parent, "expected the current proofs crate")

    # Keep the exact historical inputs separate from current Rustdoc edits.
    # The reviewed mapping includes the parent loop, slot indices, binding
    # offsets and shrink capacity. Require a fresh review if those move.
    for name, digest in [
        ("bundle", "04d18612761d511c9d5a420c06acf96168bfe67dc4c2348e87eda660b4ba8e25"),
        ("circuit", "d28e1faafd990bf14bfc3175ff3ed5eae8b433d4319abee89ebc53dc44b4d913"),
        ("mod", "97b1efb262e6687f9ca2dd61be25f9cb02f1bb39572adb01ca045b20eedb123e"
            if pinned else "7c481a0a2035790097f6c0b61e37787ed5e612ca9a2dc8125c006414b5e701cf"),
    ]:
        require(sha256((dest / f"src/layers/{name}.rs").read_bytes()).hexdigest() == digest,
                f"check the recursive layer projection against {name}.rs")

    src = dest / "src"
    # Only the visibility of the decoder changes in this disposable copy.
    ffi = src / "ffi.rs"
    ffi_digest = ("c36aae9ade19ad9e829af29c23cf2cc0a525e905addadde5d031c58b832e638f"
            if pinned else "b6106afc28b3df8fdef7596ccde2afe4fe0de3f9d9dc6a8776004e43992173c6")
    require(sha256(ffi.read_bytes()).hexdigest() == ffi_digest,
            "review the selected root parser and key path")
    code = ffi.read_text()
    require(code.count("fn decode_root_inputs(") == 1, "expected one root decoder")
    ffi.write_text(code.replace("fn decode_root_inputs(", "pub(crate) fn decode_root_inputs("))
    (src / "air").mkdir(exist_ok=True)
    (dest / "verification").mkdir()
    if pinned:
        with (src / "air.rs").open("a") as f:
            f.write("\n#[cfg(test)]\nmod amount_check;\n")
    shutil.copyfile(HERE / "RevealEquations.lean", dest / "verification/RevealEquations.lean")
    shutil.copyfile(HERE.parent / "src/air/amount_check.rs", src / "air/amount_check.rs")
    with (src / "air/amount_check.rs").open("a") as f:
        f.write('\nmod expand_check { include!("project-expand.rs"); }\n')
        f.write('\nmod wire_check { include!("project-root-wire.rs"); }\n')
    shutil.copyfile(HERE / "project-root-wire.rs", src / "air/project-root-wire.rs")
    shutil.copyfile(HERE / "rootwire/frames.txt", src / "air/frames.txt")
    shutil.copyfile(HERE / "project-expand.rs", src / "air/project-expand.rs")
    with (src / "air/amount_check.rs").open("a") as f:
        f.write('\nmod opening_check { include!("project-opening.rs"); }\n')
        f.write('\nmod hint_check { include!("project-hint.rs"); }\n')
    shutil.copyfile(HERE / "project-hint.rs", src / "air/project-hint.rs")
    with (src / "mldsa/tables.rs").open("a") as f:
        f.write("""
#[cfg(test)]
pub(crate) fn observed_hint(w: u32, h: bool) -> Option<u32> {
    hint_values(w, h).map(|values| values.4)
}
""")
    # Expose each byte-packing operation and the real message prefix in
    # the test copy, before the digest absorbs those inputs.
    for name, digest in [
        ("mod", "f90451347732e57310cf362b2a2d6adf1b8e53b811bdb9822db94da5b338600b"
            if pinned else "e39ee2eeda11ceb8ad28da849cfbd3f0e5bbb425886ead5303d9d693e738d03e"),
        ("chunk", "ac623a7ad7afc5c3ec65290a41934fd87075a7c761f6aaa9182ea96b49b7d66e"),
    ]:
        require(sha256((src / f"mldsa/{name}.rs").read_bytes()).hexdigest() == digest,
                f"check the signature input mapping for {name}.rs")
    chunk = src / "mldsa/chunk.rs"
    definition = chunk.read_text()
    start = definition.index("pub(crate) fn verify_slot(")
    end = definition.index("    let mu = shake(", start)
    message = definition[start:end].replace("fn verify_slot(", "fn message_inputs(")
    message = message.replace("content: &[Wire]) {", "content: &[Wire]) -> (Vec<Wire>, Vec<Input>) {")
    message = message.replace("let c_tilde =", "let _c_tilde =")
    chunk.write_text(definition + "\n#[cfg(test)]\n" + message +
                     "    (tr, mu_in)\n}\n\n#[cfg(test)]\n" +
                     "pub(crate) fn observe_lane(c: &mut Circuit, bytes: &[Byte; 8]) -> Wire {\n" +
                     "    lane_from_bytes(c, bytes)\n}\n")
    with (src / "air/amount_check.rs").open("a") as f:
        f.write('\nmod signed_check { include!("project-signatures.rs"); }\n')
    shutil.copyfile(HERE / "project-signatures.rs", src / "air/project-signatures.rs")
    shutil.copyfile(HERE / "project-opening.rs", src / "air/project-opening.rs")
    with (src / "air/amount_check.rs").open("a") as f:
        f.write('\nmod variant_check { include!("project-amounts.rs"); }\n')
        f.write('\nmod bit_check { include!("project-bits.rs"); }\n')
        f.write('\nmod layer_check { include!("project-layers.rs"); }\n')
    shutil.copyfile(HERE / "project-layers.rs", src / "air/project-layers.rs")
    shutil.copyfile(HERE / "project-bits.rs", src / "air/project-bits.rs")
    shutil.copyfile(HERE / "project-amounts.rs", src / "air/project-amounts.rs")
    with (src / "air/project-opening.rs").open("a") as f:
        f.write('\nmod rule_check { include!("project-rule.rs"); }\n')
        f.write('\nmod frame_check { include!("project-frames.rs"); }\n')
    shutil.copyfile(HERE / "project-frames.rs", src / "air/project-frames.rs")
    extra = decoder(source, "POLICY_REVEAL_BYTES", "policy_reveal_from_bytes")
    extra += decoder(source, "ACTION_STATEMENT_BYTES", "know_action_from_bytes")
    extra += decoder(source, "PREIMAGE_STATEMENT_BYTES", "know_preimage_from_bytes")
    (src / "air/domain-adapter.rs").write_text(extra)
    shutil.copyfile(HERE / "project-rule.rs", src / "air/project-rule.rs")
    with (src / "reveal_v2.rs").open("a") as f:
        f.write("\n" + (HERE / "example-rule.rs").read_text())
    (src / "air/adapter.rs").write_text(body)
    # Access the private public-value constructors without changing the
    # code that defines or calls them.
    for name, arg, result in (("data", "DataReveal", "Vec<u8>"),
                              ("reveal", "CoinReveal", "Vec<u8>"),
                              ("hold", "HoldContext", "Result<Vec<u8>, ProofError>")):
        with (src / f"{name}.rs").open("a") as f:
            f.write(f"\n#[cfg(test)]\npub(crate) fn observed(p: &ChainParams, x: &{arg}) -> {result} "
                    "{ public_values(p, x) }\n")
    # The ordinary checked constructor uses private Witness and carry types.
    with (src / "reveal_v2.rs").open("a") as f:
        f.write("""
#[cfg(test)]
pub(crate) fn observed_trace(params: &ChainParams, opening: &SaltedCoinOpening,
    remainder: &SaltedCoinRemainder, request: &CoinRevealV2Request) -> Assignment {
    let input = InputRule::plain();
    let (tx, carries) = checked_reveal(opening, &input, remainder, &EMPTY_RULE, request).unwrap();
    // A matching amount and marker do not establish membership.
    let mut other = SaltedCoinOpening { ..*opening };
    other.s[0] ^= 1;
    assert_eq!(other.v, opening.v);
    assert_eq!(coin_marker_v2(&other.r, &other.b, &other.salt), tx.marker);
    assert!(matches!(checked_reveal(&other, &input, remainder, &EMPTY_RULE, request),
        Err(ProofError::NotInTree)));
    let w = Witness { opening, input: &input, remainder, remainder_rule: &EMPTY_RULE };
    assignment(params, &w, &tx, carries)
}
""")
    with (src / "data.rs").open("a") as f:
        f.write("""
#[cfg(test)]
pub(crate) fn observed_trace(params: &ChainParams, opening: &SaltedDataOpening,
    request: &DataRevealRequest) -> crate::schedule::Assignment {
    use crate::hash::{EMPTY_RULE, Tree, merkle_root};
    let w = DataSecrets::reveal(opening);
    assert_eq!(request.rule, EMPTY_RULE);
    assert_eq!(merkle_root(Tree::Data, &w.commitment(&request.rule), w.position, w.path), request.root);
    let tx = DataReveal { purpose: request.purpose, root: request.root,
        marker: w.marker(), party: request.party, fee: request.fee, rule: request.rule, cf: *w.cf };
    let (_, free, dirs) = schedule_with(Some(&w));
    crate::schedule::Assignment { public: public_values(params, &tx),
        carried: w.carried_values(), free, dirs }
}
""")
    for name in ("project-cases.rs", "node-cases.txt", "node-receipts.txt", "node-path.txt",
                 "node-deposits.txt"):
        shutil.copyfile(HERE / name, src / "air" / name)


if __name__ == "__main__":
    if sys.argv[1:] == ["--revision"]:
        print(VERIFIER)
        sys.exit(0)
    _, mode, node, library, dest = sys.argv
    require(mode in ("current", "pinned"), "expected current or pinned")
    stage(Path(node), Path(library), Path(dest), mode == "pinned")
