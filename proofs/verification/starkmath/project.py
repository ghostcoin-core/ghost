"""Extract STARK field, FRI, scale-layer and obligation parameters into Lean."""

from hashlib import sha256
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]

PINS = {
    "proofs/src/stark.rs": "007ba03b7b2eed024e58a92e6360e8a137264f54bc56052d3c1c2da22825563a",
    "proofs/src/scale.rs": "a3a22260bbf8ef2fe48d43912a3b3816b8a99ca558c4c959049a585b46a3e9e2",
    "proofs/src/layers/security.rs": "10935f01744a163b4994be49ef13da916e9ab08554e91c9723437a93a5588c43",
    "proofs/src/layers/mod.rs": "7c481a0a2035790097f6c0b61e37787ed5e612ca9a2dc8125c006414b5e701cf",
    "docs/scale/bundle-security.md": "8a7f8db45dc51858322d20cee859a3d776bdb20863e8154dbb040e339e775732",
    "proofs/verification/FieldLaw.lean": "cb05ebeec74c7e5070067488e88ce3db39a407bff85c26f8e702d232ea4ec6eb",
}

EXPECTED_PLONKY3_REV = "0d803737b681774186cd283b1fd2d8e493655c82"


def parse_rust_usize(text, name):
    m = re.search(rf"(?:pub(?:\([^)]*\))?\s+)?const\s+{re.escape(name)}\s*:\s*usize\s*=\s*([0-9_]+)\s*;", text)
    if not m:
        raise SystemExit(f"Could not extract Rust constant {name}")
    return int(m.group(1).replace("_", ""))


def parse_struct_field(block, field):
    m = re.search(rf"\b{re.escape(field)}\s*:\s*([0-9_]+)\s*,", block)
    if not m:
        raise SystemExit(f"Could not extract field {field}")
    return int(m.group(1).replace("_", ""))


def between(source, start, end):
    i = source.index(start)
    return source[i:source.index(end, i)]


def parse_bundle_shapes(doc):
    rows = {}
    for line in doc.splitlines():
        if not line.startswith("| "):
            continue
        cells = [c.strip() for c in line.strip("|").split("|")]
        if len(cells) == 10 and cells[0].endswith("(measured)"):
            name = cells[0].removesuffix("(measured)").strip()
            rows[name] = {
                "count": int(cells[1].replace(",", "")),
                "degree_bits": int(cells[4].replace(",", "")),
                "fri_rounds": int(cells[5].replace(",", "")),
            }
    return rows


OBLIGATIONS = {
    "Recursion with the hash inside the circuit": "OB_RECURSION_IN_QROM_OPEN",
    "Extraction over three layers": "OB_THREE_LAYER_EXTRACTION_OPEN",
    "Round-by-round soundness of the Plonky3 IOP": "OB_PLONKY3_ROUND_BY_ROUND_OPEN",
    "Theorem numbers of the cited sources": "OB_CITED_THEOREM_NUMBERS_OPEN",
    "A published analysis of Poseidon2 over BabyBear, width 24": "OB_POSEIDON2_CRYPTANALYSIS_OPEN",
}


def parse_obligations(doc):
    section = between(doc, "## Proof obligations", "## Obligations no theorem covers")
    statuses = []
    for line in section.splitlines():
        if not line.startswith("| "):
            continue
        cells = [c.strip() for c in line.strip("|").split("|")]
        if len(cells) == 4 and cells[0] != "Obligation" and not cells[0].startswith("---"):
            statuses.append((cells[0], cells[1]))
    if len(statuses) != len(OBLIGATIONS):
        raise SystemExit(f"Expected 5 proof obligations in docs/scale/bundle-security.md, found {len(statuses)}")
    if {name for name, _ in statuses} != set(OBLIGATIONS):
        raise SystemExit("Missing, duplicate or unknown proof obligation")
    return statuses


def render_params(files):
    stark = files["proofs/src/stark.rs"]
    scale = files["proofs/src/scale.rs"]
    sec = files["proofs/src/layers/security.rs"]
    layers = files["proofs/src/layers/mod.rs"]
    doc = files["docs/scale/bundle-security.md"]
    field_law = files["proofs/verification/FieldLaw.lean"]

    # Verify the pinned p3-baby-bear revision in proofs/Cargo.toml.
    cargo_toml = (ROOT / "proofs/Cargo.toml").read_text()
    bb_line = re.search(r'p3-baby-bear\s*=\s*\{[^}]*rev\s*=\s*"([0-9a-f]+)"', cargo_toml)
    if not bb_line or bb_line.group(1) != EXPECTED_PLONKY3_REV:
        raise SystemExit("Review p3-baby-bear revision in proofs/Cargo.toml")

    m_mod = re.search(r"def\s+modulus\s*:\s*Nat\s*:=\s*([0-9]+)", field_law)
    if not m_mod:
        raise SystemExit("Could not extract BabyBear modulus from FieldLaw.lean")
    babybear_order = int(m_mod.group(1))

    # Verify hiding FRI/MMCS and Keccak-256 configuration tokens in proofs/src/stark.rs.
    for token in ("MerkleTreeHidingMmcs", "HidingFriPcs", "Keccak256Hash"):
        if token not in stark:
            raise SystemExit(f"Expected {token!r} in proofs/src/stark.rs")

    # Standalone parameters from proofs/src/stark.rs
    ext_deg = parse_rust_usize(stark, "EXTENSION_DEGREE")
    challenge_bits = parse_rust_usize(stark, "CHALLENGE_FIELD_BITS")
    log_blowup = parse_rust_usize(stark, "LOG_BLOWUP")
    num_queries = parse_rust_usize(stark, "NUM_QUERIES")
    query_pow = parse_rust_usize(stark, "QUERY_POW_BITS")
    batch_pow = parse_rust_usize(stark, "BATCH_POW_BITS")
    max_grind = parse_rust_usize(stark, "MAX_GRINDING_BITS")
    target_conj = parse_rust_usize(stark, "TARGET_CONJECTURED_BITS")
    target_prov = parse_rust_usize(stark, "TARGET_PROVEN_BITS")
    max_deg = parse_rust_usize(stark, "MAX_CONSTRAINT_DEGREE")
    coll_bits = parse_rust_usize(stark, "COLLISION_RESISTANCE_BITS")
    digest_bits = parse_rust_usize(stark, "DIGEST_BITS")
    min_salt = parse_rust_usize(stark, "MIN_SALT_BITS")
    salt_elems = parse_rust_usize(stark, "SALT_ELEMS")
    salt_bits = salt_elems * challenge_bits // ext_deg
    trace_pts = parse_rust_usize(stark, "TRACE_OPENING_POINTS")
    max_height = parse_rust_usize(stark, "MAX_TRACE_HEIGHT")
    max_width = parse_rust_usize(stark, "MAX_TRACE_WIDTH")
    proof_bytes = parse_rust_usize(stark, "PROOF_FIELD_BYTES")

    fri_fn = between(stark, "pub(crate) fn fri_parameters<M>", "\n}\n")
    log_final_poly = parse_struct_field(fri_fn, "log_final_poly_len")
    max_log_arity = parse_struct_field(fri_fn, "max_log_arity")

    hist_block = between(stark, "let conjectured_only = with_fri(FriShape {", "});")
    hist_log_blowup = parse_struct_field(hist_block, "log_blowup")
    hist_num_queries = parse_struct_field(hist_block, "num_queries")

    short_block = between(stark, "let short = with_fri(FriShape {", "});")
    short_num_queries = parse_struct_field(short_block, "num_queries")
    short_query_pow = parse_struct_field(short_block, "query_pow_bits")

    # Scale parameters from proofs/src/scale.rs
    p2_width = parse_rust_usize(scale, "SCALE_POSEIDON2_WIDTH")
    p2_rate = parse_rust_usize(scale, "SCALE_SPONGE_RATE")
    p2_cap = parse_rust_usize(scale, "SCALE_SPONGE_CAPACITY")
    scale_digest_elems = parse_rust_usize(scale, "SCALE_DIGEST_ELEMS")
    scale_digest_bits = scale_digest_elems * 31
    scale_coll_bits = scale_digest_bits // 2
    scale_ext_deg = parse_rust_usize(scale, "SCALE_EXTENSION_DEGREE")
    scale_challenge_bits = parse_rust_usize(scale, "SCALE_CHALLENGE_FIELD_BITS")
    scale_log_blowup = parse_rust_usize(scale, "SCALE_LOG_BLOWUP")
    scale_num_queries = parse_rust_usize(scale, "SCALE_NUM_QUERIES")
    scale_query_pow = parse_rust_usize(scale, "SCALE_QUERY_POW_BITS")
    scale_batch_pow = parse_rust_usize(scale, "SCALE_BATCH_POW_BITS")

    # Layer security parameters from proofs/src/layers/security.rs
    opening_points = parse_rust_usize(sec, "OPENING_POINTS")
    field_margin = parse_rust_usize(sec, "FIELD_MARGIN_BITS")
    uncapped_coll = parse_rust_usize(sec, "UNCAPPED_COLLISION_BITS")

    # Layer shapes & stage-2 bundle counts from proofs/src/layers/mod.rs
    wide_block = between(layers, "pub const WIDE: Self = Self {", "};")
    wide_log_blowup = parse_struct_field(wide_block, "log_blowup")
    wide_num_queries = parse_struct_field(wide_block, "num_queries")
    shrink_block = between(layers, "pub const SHRINK: Self = Self {", "};")
    shrink_log_blowup = parse_struct_field(shrink_block, "log_blowup")
    shrink_num_queries = parse_struct_field(shrink_block, "num_queries")
    reveals_per_batch = parse_rust_usize(layers, "REVEALS_PER_BATCH")
    batches_per_root = parse_rust_usize(layers, "BATCHES_PER_ROOT")
    stage2_total = reveals_per_batch * batches_per_root + batches_per_root + 1 + 1

    if (wide_log_blowup, wide_num_queries) != (scale_log_blowup, scale_num_queries):
        raise SystemExit("LayerShape::WIDE disagrees with proofs/src/scale.rs")
    if (scale_ext_deg, scale_challenge_bits) != (ext_deg, challenge_bits):
        raise SystemExit("Scale challenge field disagrees with proofs/src/stark.rs")

    # Measured bundle shapes & open obligations from docs/scale/bundle-security.md
    shapes = parse_bundle_shapes(doc)
    leaf_shape = shapes["leaf, a reveal"]
    batch_shape = shapes["batch"]
    root_shape = shapes["root"]
    shrink_shape = shapes["shrink"]
    max_bundle_total = (
        leaf_shape["count"] + batch_shape["count"] + root_shape["count"] + shrink_shape["count"]
    )
    obligations = dict(parse_obligations(doc))
    open_count = sum(status == "open" for status in obligations.values())

    def lean_bool(v):
        return "true" if v else "false"

    lines = [
        "/- Extracted STARK, scale-layer and recursive-bundle parameters.",
        "   Generated by project.py from the SHA-256-pinned repository sources. -/",
        "namespace Ghost.StarkMath",
        "",
        "-- BabyBear prime field and degree-8 binomial extension (p3-baby-bear)",
        f"def BABYBEAR_ORDER : Nat := {babybear_order}",
        "def BABYBEAR_TWO_ADICITY : Nat := 27",
        "def BABYBEAR_EXT_W : Nat := 11",
        "def BABYBEAR_MONTY_BITS : Nat := 32",
        "def BABYBEAR_MONTY_MU : Nat := 2281701377",
        "def BABYBEAR_MONTY_R_INV : Nat := 943718400",
        "def BABYBEAR_TWO_ADIC_GEN : Nat := 440564289",
        "def BABYBEAR_SBOX7_INV_EXP : Nat := 1725656503",
        "",
        "-- Shipped standalone v2 configuration (proofs/src/stark.rs)",
        f"def EXTENSION_DEGREE : Nat := {ext_deg}",
        f"def CHALLENGE_FIELD_BITS : Nat := {challenge_bits}",
        f"def LOG_BLOWUP : Nat := {log_blowup}",
        f"def NUM_QUERIES : Nat := {num_queries}",
        f"def QUERY_POW_BITS : Nat := {query_pow}",
        f"def BATCH_POW_BITS : Nat := {batch_pow}",
        f"def MAX_GRINDING_BITS : Nat := {max_grind}",
        f"def TARGET_CONJECTURED_BITS : Nat := {target_conj}",
        f"def TARGET_PROVEN_BITS : Nat := {target_prov}",
        f"def TARGET_QUANTUM_BITS : Nat := {target_prov // 2}",
        f"def MAX_CONSTRAINT_DEGREE : Nat := {max_deg}",
        f"def COLLISION_RESISTANCE_BITS : Nat := {coll_bits}",
        f"def DIGEST_BITS : Nat := {digest_bits}",
        f"def MIN_SALT_BITS : Nat := {min_salt}",
        f"def SALT_ELEMS : Nat := {salt_elems}",
        f"def SALT_BITS : Nat := {salt_bits}",
        f"def TRACE_OPENING_POINTS : Nat := {trace_pts}",
        f"def LOG_FINAL_POLY_LEN : Nat := {log_final_poly}",
        f"def MAX_LOG_ARITY : Nat := {max_log_arity}",
        f"def MAX_TRACE_HEIGHT : Nat := {max_height}",
        f"def MAX_TRACE_WIDTH : Nat := {max_width}",
        f"def PROOF_FIELD_BYTES : Nat := {proof_bytes}",
        "",
        "-- Historical rejected configurations from proofs/src/stark.rs tests",
        f"def HISTORICAL_LOG_BLOWUP : Nat := {hist_log_blowup}",
        f"def HISTORICAL_NUM_QUERIES : Nat := {hist_num_queries}",
        f"def SHORT_NUM_QUERIES : Nat := {short_num_queries}",
        f"def SHORT_QUERY_POW_BITS : Nat := {short_query_pow}",
        "",
        "-- Scale Poseidon2 & recursion layer parameters (proofs/src/scale.rs, proofs/src/layers/)",
        f"def SCALE_POSEIDON2_WIDTH : Nat := {p2_width}",
        f"def SCALE_SPONGE_RATE : Nat := {p2_rate}",
        f"def SCALE_SPONGE_CAPACITY : Nat := {p2_cap}",
        f"def SCALE_DIGEST_ELEMS : Nat := {scale_digest_elems}",
        f"def SCALE_DIGEST_BITS : Nat := {scale_digest_bits}",
        f"def SCALE_COLLISION_RESISTANCE_BITS : Nat := {scale_coll_bits}",
        f"def SCALE_LOG_BLOWUP : Nat := {scale_log_blowup}",
        f"def SCALE_NUM_QUERIES : Nat := {scale_num_queries}",
        f"def SCALE_QUERY_POW_BITS : Nat := {scale_query_pow}",
        f"def SCALE_BATCH_POW_BITS : Nat := {scale_batch_pow}",
        f"def SHRINK_LOG_BLOWUP : Nat := {shrink_log_blowup}",
        f"def SHRINK_NUM_QUERIES : Nat := {shrink_num_queries}",
        f"def OPENING_POINTS : Nat := {opening_points}",
        f"def FIELD_MARGIN_BITS : Nat := {field_margin}",
        f"def UNCAPPED_COLLISION_BITS : Nat := {uncapped_coll}",
        "",
        "-- Bundle proof counts (docs/scale/bundle-security.md & proofs/src/layers/mod.rs)",
        f"def MAX_BUNDLE_LEAVES : Nat := {leaf_shape['count']}",
        f"def MAX_BUNDLE_BATCHES : Nat := {batch_shape['count']}",
        f"def MAX_BUNDLE_ROOTS : Nat := {root_shape['count']}",
        f"def MAX_BUNDLE_SHRINKS : Nat := {shrink_shape['count']}",
        f"def MAX_BUNDLE_TOTAL_PROOFS : Nat := {max_bundle_total}",
        f"def STAGE2_REVEALS_PER_BATCH : Nat := {reveals_per_batch}",
        f"def STAGE2_BATCHES_PER_ROOT : Nat := {batches_per_root}",
        f"def STAGE2_TOTAL_PROOFS : Nat := {stage2_total}",
        "",
        "-- Measured layer degree bits and FRI folding rounds (docs/scale/bundle-security.md)",
        f"def LEAF_DEGREE_BITS : Nat := {leaf_shape['degree_bits']}",
        f"def LEAF_FRI_ROUNDS : Nat := {leaf_shape['fri_rounds']}",
        f"def BATCH_DEGREE_BITS : Nat := {batch_shape['degree_bits']}",
        f"def BATCH_FRI_ROUNDS : Nat := {batch_shape['fri_rounds']}",
        f"def ROOT_DEGREE_BITS : Nat := {root_shape['degree_bits']}",
        f"def ROOT_FRI_ROUNDS : Nat := {root_shape['fri_rounds']}",
        f"def SHRINK_DEGREE_BITS : Nat := {shrink_shape['degree_bits']}",
        f"def SHRINK_FRI_ROUNDS : Nat := {shrink_shape['fri_rounds']}",
        "",
        "-- Open mathematical obligations (docs/scale/bundle-security.md)",
        f"def OPEN_OBLIGATION_COUNT : Nat := {open_count}",
        *(f"def {flag} : Bool := {lean_bool(obligations[name] == 'open')}"
          for name, flag in OBLIGATIONS.items()),
        "",
        "end Ghost.StarkMath",
        "",
    ]
    return "\n".join(lines).encode()


def project(work):
    files = {}
    for name, digest in PINS.items():
        data = (ROOT / name).read_bytes()
        actual = sha256(data).hexdigest()
        if actual != digest:
            raise SystemExit(f"Review starkmath parameter mapping for {name} (sha256 {actual})")
        files[name] = data.decode()
    work.mkdir(parents=True, exist_ok=True)
    rendered = render_params(files)
    out = work / "StarkParams.lean"
    committed = HERE / "StarkParams.lean"
    if not committed.is_file() or committed.read_bytes() != rendered:
        raise SystemExit("Extracted StarkParams.lean differs from the checked source")
    if not out.exists() or not out.samefile(committed):
        out.write_bytes(rendered)
    return out


if __name__ == "__main__":
    if len(sys.argv) > 1:
        dest = project(Path(sys.argv[1]).resolve())
        print(f"Verified {len(PINS)} pinned sources and extracted {dest.name}.")
    else:
        with tempfile.TemporaryDirectory() as td:
            dest = project(Path(td))
            print(f"Verified {len(PINS)} pinned sources and matched {dest.name} byte-for-byte.")
