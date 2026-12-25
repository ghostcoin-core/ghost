"""Extract production Rust and Go ASTs to Lean, run live differential checks,
and verify byte-for-byte agreement with the checked-in Lean artifacts.

Usage:
    python3 -B project.py <ghost_node_dir> <work_dir> [--write]
"""

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PROOFS_DIR = HERE.parents[1]
REPO_ROOT = HERE.parents[2]

RUST_SOURCES = {
    "proofs/src/amount.rs": "18435107a95df68ebce96ecdf5fddde0f73b0a238e41e9a6f0e850e6b990619e",
    "proofs/src/binding.rs": "718998a651b04bdcec218d2e9672dc3efbbd3215556d331cabc3394d206f4c72",
    "proofs/src/bounded.rs": "606d28aecd307e43e166275a30067c234f772df6b8a0f0edd26fa78dc23381a6",
    "proofs/src/reveal_v2.rs": "fc37fdf32821126ed0c7f52abe59d3407dc557d80c84447874095ddd17b60b79",
    "proofs/src/stark.rs": "007ba03b7b2eed024e58a92e6360e8a137264f54bc56052d3c1c2da22825563a",
    "proofs/src/hash.rs": "54f60c45a3afb8b2ff672b5933c4225afebcf75eccd33aaac06f14f45c61975a",
    "client/src/header_chain.rs": "7e7e4fcbc2642a1a8ac72bc000f53ab571f6e9d49910d38ecafcf591e460ffb4",
}

GO_SOURCES = {
    "consensus/ghostrules/params.go": "022abcfb5c875896944d1fac40357c0716572de65a5ad108526211ad28f79945",
    "consensus/ghostrules/reward.go": "1ed95f281af3d167920de97ee21ec6ca0695e6429c7470549885474ee0ad09b3",
    "consensus/ghostrules/timestamp.go": "a249c033370b07e7eb301f8f5b7bd46b6b40b319746b5a5cb7f25d6aee421e69",
    "core/types/tx_ghost_private.go": "5c244e7613c101c2dc45fde9af6b2deb922ad06241ddd88972ef4f9d1f5a7974",
    "core/ghostpriv/ghostpriv.go": "db4ff21d2b747360f52b8b16f7b30394457f537cc4899a758000b74ffcdd07cf",
    "core/ghostpriv/reveal.go": "650c1e28bfab5bbc826cc8ccddb50ac16fde5669470f1935de00cd5fa7f62aa7",
    "core/ghostpriv/escrow.go": "38de2a909db3cf77d6a3b7b6c01b2328d7d8d48d0460935ecfb7658c13b37c14",
}

SYN_LOCKED_PACKAGES = {
    ("proc-macro2", "1.0.107"),
    ("quote", "1.0.47"),
    ("syn", "2.0.119"),
    ("unicode-ident", "1.0.27"),
}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def verify_pins(node):
    for rel, expected in RUST_SOURCES.items():
        path = REPO_ROOT / rel
        require(path.is_file(), f"Missing Rust source: {rel}")
        actual = sha256(path.read_bytes()).hexdigest()
        require(actual == expected, f"Rust source pin mismatch for {rel}: got {actual}, want {expected}")
    for rel, expected in GO_SOURCES.items():
        path = node / rel
        require(path.is_file(), f"Missing Go source: {rel}")
        actual = sha256(path.read_bytes()).hexdigest()
        require(actual == expected, f"Go source pin mismatch for {rel}: got {actual}, want {expected}")


def build_extractor_lockfile():
    """Extract the exact locked syn/proc-macro2/quote/unicode-ident packages
    from proofs/Cargo.lock so extract_rust compiles deterministically."""
    lock_text = (PROOFS_DIR / "Cargo.lock").read_text(encoding="utf-8")
    blocks = lock_text.split("\n[[package]]\n")
    kept = []
    found = set()
    for block in blocks[1:]:
        name = None
        version = None
        for line in block.splitlines():
            if line.startswith('name = "'):
                name = line.split('"')[1]
            elif line.startswith('version = "'):
                version = line.split('"')[1]
        if (name, version) in SYN_LOCKED_PACKAGES:
            kept.append("[[package]]\n" + block.strip() + "\n")
            found.add((name, version))
    require(found == SYN_LOCKED_PACKAGES, f"Missing syn packages in proofs/Cargo.lock: {SYN_LOCKED_PACKAGES - found}")
    header = (
        "# Auto-generated from proofs/Cargo.lock for staged extract_rust.\n"
        "version = 4\n\n"
        "[[package]]\n"
        'name = "codeproofs-extract-rust"\n'
        'version = "0.1.0"\n'
        "dependencies = [\n"
        ' "syn",\n'
        "]\n\n"
    )
    return header + "\n".join(kept)


def run_rust_extractor(work):
    stage = work / "rust-extractor"
    if stage.exists():
        shutil.rmtree(stage)
    (stage / "src").mkdir(parents=True)
    (stage / "Cargo.toml").write_text(
        '[package]\n'
        'name = "codeproofs-extract-rust"\n'
        'version = "0.1.0"\n'
        'edition = "2024"\n'
        'publish = false\n\n'
        "[workspace]\n\n"
        "[dependencies]\n"
        'syn = { version = "=2.0.119", features = ["full"] }\n',
        encoding="utf-8",
    )
    (stage / "Cargo.lock").write_text(build_extractor_lockfile(), encoding="utf-8")
    shutil.copyfile(HERE / "extract_rust.rs", stage / "src/main.rs")
    out_lean = work / "ExtractedRust.lean"
    env = {
        **os.environ,
        "CARGO_TARGET_DIR": str(work / "cargo-extract-rust"),
        "CARGO_PROFILE_DEV_DEBUG": "0",
        "CARGO_PROFILE_DEV_INCREMENTAL": "false",
    }
    subprocess.run(
        ["cargo", "run", "--locked", "--quiet", "--", str(REPO_ROOT), str(out_lean)],
        cwd=stage,
        env=env,
        check=True,
    )
    return out_lean


def run_go_extractor(node, work):
    out_lean = work / "ExtractedGo.lean"
    env = {**os.environ, "GO111MODULE": "off", "GOTOOLCHAIN": "local"}
    subprocess.run(
        ["go", "run", str(HERE / "extract_go.go"), str(node), str(out_lean)],
        cwd=work,
        env=env,
        check=True,
    )
    return out_lean


def run_go_differential(node, work):
    obs_path = work / "go_observations.txt"
    overlay_path = work / "go_overlay.json"
    overlay = {
        "Replace": {
            str(node / "core/ghostpriv/codeproofs_record_test.go"): str(HERE / "record_test.go"),
        }
    }
    overlay_path.write_text(json.dumps(overlay), encoding="utf-8")
    env = {
        **os.environ,
        "GOTOOLCHAIN": "local",
        "GHOST_CODEPROOFS_GO_OBS": str(obs_path),
    }
    subprocess.run(
        [
            "go", "test", "-mod=readonly", "-count=1",
            f"-overlay={overlay_path}",
            "-run", "^TestRecordCodeProofs$",
            "./core/ghostpriv",
        ],
        cwd=node,
        env=env,
        check=True,
    )
    require(obs_path.is_file(), "Go differential test produced no observation file")
    return obs_path.read_text(encoding="utf-8").splitlines()


def run_rust_differential(work):
    stage = work / "rust-diff-proofs"
    if stage.exists():
        shutil.rmtree(stage)
    (stage / "verification").mkdir(parents=True)
    for name in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(PROOFS_DIR / name, stage / name)
    for name in ("src", "keys"):
        shutil.copytree(PROOFS_DIR / name, stage / name)
    shutil.copyfile(PROOFS_DIR / "verification/RevealEquations.lean", stage / "verification/RevealEquations.lean")
    shutil.copyfile(HERE / "diff_rust.rs", stage / "src/codeproofs_diff.rs")
    with (stage / "src/lib.rs").open("a", encoding="utf-8") as f:
        f.write("\n#[cfg(test)]\nmod codeproofs_diff;\n")
    obs_path = work / "rust_observations.txt"
    env = {
        **os.environ,
        "GHOST_CODEPROOFS_RUST_OBS": str(obs_path),
        "CARGO_TARGET_DIR": str(work / "cargo-diff-rust"),
        "CARGO_PROFILE_TEST_OPT_LEVEL": "0",
        "CARGO_PROFILE_TEST_DEBUG": "0",
        "CARGO_PROFILE_TEST_INCREMENTAL": "false",
    }
    res = subprocess.run(
        [
            "cargo", "test", "--locked", "--lib", "--",
            "codeproofs_diff::record_rust_observations", "--exact", "--test-threads=1",
        ],
        cwd=stage,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=False,
    )
    if res.returncode != 0:
        print(res.stdout, end="", flush=True)
        res.check_returncode()
    require(
        "test codeproofs_diff::record_rust_observations ... ok" in res.stdout,
        "Rust differential test did not execute record_rust_observations",
    )
    require(obs_path.is_file(), "Rust differential test produced no observation file")
    return obs_path.read_text(encoding="utf-8").splitlines()


def emit_observed_cases(work, rust_lines, go_lines):
    rust_amount = []
    rust_limbs = []
    rust_carries = None
    rust_reveal_v2 = None
    rust_reveal_v2_digest = None
    rust_bb_u8 = []
    rust_bounded = None
    rust_ef8_mul = None
    rust_interp = {}
    rust_interp_invs = {}
    rust_interp_diffs = []
    rust_folder = None

    for line in rust_lines:
        parts = line.split()
        tag = parts[0]
        if tag == "rust_amount":
            idx = int(parts[1])
            ok = parts[2]
            idx_lean = "none" if idx < 0 else f"(some {idx})"
            rust_amount.append(f"  ({idx_lean}, {ok})")
        elif tag == "rust_limb":
            rust_limbs.append(f"  ({parts[1]}, {parts[2]}, {parts[3]}, {parts[4]}, {parts[5]})")
        elif tag == "rust_carries":
            rust_carries = f"[{', '.join(parts[1:])}]"
        elif tag == "rust_reveal_v2":
            rust_reveal_v2 = f"[{', '.join(parts[1:])}]"
        elif tag == "rust_reveal_v2_digest":
            require(len(parts) == 33, f"Expected 32 digest bytes, got {len(parts) - 1}")
            rust_reveal_v2_digest = f"[{', '.join(parts[1:])}]"
        elif tag == "rust_bb_u8":
            rust_bb_u8.append(f"  ({parts[1]}, {parts[2]}, {parts[3]})")
        elif tag == "rust_bounded":
            rust_bounded = f"({parts[1]}, {parts[2]}, {parts[3]})"
        elif tag == "rust_ef8_mul":
            rust_ef8_mul = f"[{', '.join(parts[1:])}]"
        elif tag == "rust_interp":
            branch = parts[1]
            rust_interp[branch] = (int(parts[2]), int(parts[3]), [int(x) for x in parts[4:]])
        elif tag == "rust_interp_inv":
            rust_interp_invs[parts[1]] = [int(x) for x in parts[2:]]
        elif tag == "rust_interp_diff":
            rust_interp_diffs.append((int(parts[1]), int(parts[2]), [int(x) for x in parts[3:]]))
        elif tag == "rust_folder":
            rust_folder = f"[{', '.join(parts[1:])}]"
        else:
            raise SystemExit(f"Unexpected Rust observation line: {line}")

    go_rewards = []
    go_timestamps = []
    go_win_starts = []
    go_win_fees = []
    go_cover = []
    go_decode = []
    go_read_amount = []
    go_escrow = []

    for line in go_lines:
        parts = line.split()
        tag = parts[0]
        if tag == "reward":
            prof = "Launch30s" if parts[1] == "launch30s" else "Launch60s"
            go_rewards.append(f"  ({prof}, {parts[2]}, {parts[3]})")
        elif tag == "timestamp":
            go_timestamps.append(f"  ({parts[1]}, {parts[2]}, {parts[3]}, TimestampResult.{parts[4]})")
        elif tag == "window_start":
            go_win_starts.append(f"  ({parts[1]}, {parts[2]})")
        elif tag == "window_fee":
            bref, gas, st = int(parts[1]), parts[2], parts[3]
            bref_lean = f"({bref} : Int)"
            if st == "ok":
                res = (
                    f"Except.ok {{ price := {parts[4]}, basePart := {parts[5]}, "
                    f"burn := {parts[6]}, tip := {parts[7]}, total := {parts[8]} }}"
                )
            else:
                res = "Except.error FeeError.baseFee"
            go_win_fees.append(f"  ({bref_lean}, {gas}, {res})")
        elif tag == "cover_gas":
            price, total, beta, gas, st, burn, tip = (
                parts[1], parts[2], int(parts[3]), parts[4], parts[5], parts[6], parts[7]
            )
            beta_lean = f"({beta} : Int)"
            if st == "ok":
                res = f"Except.ok ({burn}, {tip})"
            else:
                res = f"Except.error FeeError.{st}"
            go_cover.append(f"  ({price}, {total}, {beta_lean}, {gas}, {res})")
        elif tag == "decode_reveal":
            tx_t, env_l, ver, tz, st, ov, og = parts[1:8]
            if st == "ok":
                res = f"Except.ok ({ov}, {og})"
            else:
                res = f"Except.error RevealDispatchError.{st}"
            go_decode.append(f"  ({tx_t}, {env_l}, {ver}, {tz}, {res})")
        elif tag == "read_amount":
            length, bad_idx, ok = parts[1], int(parts[2]), parts[3]
            bad_lean = "none" if bad_idx < 0 else f"(some {bad_idx})"
            go_read_amount.append(f"  ({length}, {bad_lean}, {ok})")
        elif tag == "escrow":
            (
                b_open, b_nonce, b_rem, b_out, b_paid, b_rec, b_deb, b_forf,
                op, arg, st,
                a_open, a_nonce, a_rem, a_paid, a_rec, a_deb, a_forf, a_bal
            ) = parts[1:20]
            before_s = (
                f"{{ openFlag := {b_open}, actionNonce := {b_nonce}, remaining := {b_rem}, "
                f"out := {b_out}, paid := {b_paid}, recommitted := {b_rec}, "
                f"actionDebits := {b_deb}, forfeited := {b_forf} }}"
            )
            op_lean = {
                "pay": f"EscrowOp.pay {arg}",
                "recommit": f"EscrowOp.recommit {arg}",
                "debit": f"EscrowOp.debit {arg}",
                "close": "EscrowOp.close",
            }[op]
            if st == "ok":
                after_s = (
                    f"{{ openFlag := {a_open}, actionNonce := {a_nonce}, remaining := {a_rem}, "
                    f"out := {b_out}, paid := {a_paid}, recommitted := {a_rec}, "
                    f"actionDebits := {a_deb}, forfeited := {a_forf} }}"
                )
                res_lean = f"Except.ok ({after_s}, {a_bal})"
            else:
                require(
                    (a_open, a_nonce, a_rem, a_paid, a_rec, a_deb, a_forf)
                    == (b_open, b_nonce, b_rem, b_paid, b_rec, b_deb, b_forf),
                    f"Rejected escrow operation {op}({arg}) mutated observed slot state",
                )
                res_lean = f"Except.error EscrowError.{st}"
            go_escrow.append(f"  ({before_s}, {op_lean}, {res_lean})")
        else:
            raise SystemExit(f"Unexpected Go observation line: {line}")

    require(len(rust_amount) == 6, "Unexpected rust_amount count")
    require(len(rust_limbs) == 6, "Unexpected rust_limb count")
    require(rust_carries is not None and rust_reveal_v2 is not None and rust_reveal_v2_digest is not None, "Missing rust reveal/carries")
    require(len(rust_bb_u8) == 6, "Unexpected rust_bb_u8 count")
    require(rust_bounded is not None and rust_ef8_mul is not None and rust_folder is not None, "Missing rust evaluator obs")
    require(set(rust_interp.keys()) == {"ondomain", "zero", "adjusted"}, "Missing rust_interp branches")
    require(set(rust_interp_invs.keys()) == {"invN", "invNGN", "invZ"}, "Missing rust_interp_invs")
    require(len(rust_interp_diffs) == 4, "Unexpected rust_interp_diffs count")
    require(len(go_rewards) == 24, f"Unexpected go_rewards count: {len(go_rewards)}")
    require(len(go_timestamps) == 12, f"Unexpected go_timestamps count: {len(go_timestamps)}")
    require(len(go_escrow) == 11, f"Unexpected go_escrow count: {len(go_escrow)}")

    g_val, h_gen_val, on_vec = rust_interp["ondomain"]
    _, _, zero_vec = rust_interp["zero"]
    _, _, adj_vec = rust_interp["adjusted"]

    def fmt_list(xs):
        return "[" + ", ".join(str(x) for x in xs) + "]"

    diffs_str = ",\n".join(
        f"  ({xi}, {fmt_list(inv_d)})" for _, xi, inv_d in sorted(rust_interp_diffs)
    )

    lean_text = (
        "/- Mechanically generated from live Rust, Plonky3, and Go differential test runs\n"
        "   by project.py. Do not edit by hand; regenerate via project.py. -/\n\n"
        "import ExtractedRust\n"
        "import ExtractedGo\n"
        "import GoCoreProofs\n\n"
        "namespace Ghost.CodeProofs.Observed\n\n"
        "open Ghost.CodeProofs.Go\n\n"
        "def obsRustAmount : List (Option Nat × Bool) := [\n"
        + ",\n".join(rust_amount) + "\n]\n\n"
        "def obsRustLimbs : List (Nat × Nat × Nat × Nat × Nat) := [\n"
        + ",\n".join(rust_limbs) + "\n]\n\n"
        f"def obsRustCarries : List Nat := {rust_carries}\n\n"
        f"def obsRustRevealV2Summary : List Nat := {rust_reveal_v2}\n\n"
        f"def obsRustRevealV2Digest : List Nat := {rust_reveal_v2_digest}\n\n"
        "def obsRustBBFromU8 : List (Nat × Nat × Nat) := [\n"
        + ",\n".join(rust_bb_u8) + "\n]\n\n"
        f"def obsRustBounded : Bool × Bool × Bool := {rust_bounded}\n\n"
        f"def obsRustEF8Mul : List Nat := {rust_ef8_mul}\n\n"
        f"def obsInterpShift : Nat := {g_val}\n"
        f"def obsInterpGen : Nat := {h_gen_val}\n"
        f"def obsInterpOnDomain : List Nat := {fmt_list(on_vec)}\n"
        f"def obsInterpZero : List Nat := {fmt_list(zero_vec)}\n"
        f"def obsInterpAdjusted : List Nat := {fmt_list(adj_vec)}\n"
        f"def obsInterpInvN : List Nat := {fmt_list(rust_interp_invs['invN'])}\n"
        f"def obsInterpInvNGN : List Nat := {fmt_list(rust_interp_invs['invNGN'])}\n"
        f"def obsInterpInvZ : List Nat := {fmt_list(rust_interp_invs['invZ'])}\n"
        "def obsInterpDiffs : List (Nat × List Nat) := [\n"
        + diffs_str + "\n]\n\n"
        f"def obsRustFolderAcc : List Nat := {rust_folder}\n\n"
        "def obsGoRewards : List (GoParams × Nat × Nat) := [\n"
        + ",\n".join(go_rewards) + "\n]\n\n"
        "def obsGoTimestamps : List (Nat × Nat × Nat × TimestampResult) := [\n"
        + ",\n".join(go_timestamps) + "\n]\n\n"
        "def obsGoWindowStarts : List (Nat × Nat) := [\n"
        + ",\n".join(go_win_starts) + "\n]\n\n"
        "def obsGoWindowFees : List (Int × Nat × Except FeeError GoFee) := [\n"
        + ",\n".join(go_win_fees) + "\n]\n\n"
        "def obsGoCoverGas : List (Nat × Nat × Int × Nat × Except FeeError (Nat × Nat)) := [\n"
        + ",\n".join(go_cover) + "\n]\n\n"
        "def obsGoDecodeReveal : List (Nat × Nat × Nat × Bool × Except RevealDispatchError (Nat × Nat)) := [\n"
        + ",\n".join(go_decode) + "\n]\n\n"
        "def obsGoReadAmount : List (Nat × Option Nat × Bool) := [\n"
        + ",\n".join(go_read_amount) + "\n]\n\n"
        "def obsGoEscrow : List (GoEscrowSlot × EscrowOp × Except EscrowError (GoEscrowSlot × Bool)) := [\n"
        + ",\n".join(go_escrow) + "\n]\n\n"
        "end Ghost.CodeProofs.Observed\n"
    )
    out_path = work / "ObservedCases.lean"
    out_path.write_text(lean_text, encoding="utf-8")
    return out_path


def main(argv):
    write_mode = False
    args = []
    for a in argv:
        if a == "--write":
            write_mode = True
        else:
            args.append(a)
    require(len(args) == 2, "Usage: project.py <ghost_node_dir> <work_dir> [--write]")
    node = Path(args[0]).resolve()
    work = Path(args[1]).resolve()
    work.mkdir(parents=True, exist_ok=True)

    verify_pins(node)
    print(f"Verified SHA-256 pins for {len(RUST_SOURCES)} Rust and {len(GO_SOURCES)} Go production files.", flush=True)

    rust_lean = run_rust_extractor(work)
    go_lean = run_go_extractor(node, work)
    go_obs = run_go_differential(node, work)
    rust_obs = run_rust_differential(work)
    obs_lean = emit_observed_cases(work, rust_obs, go_obs)

    generated = [
        ("ExtractedRust.lean", rust_lean),
        ("ExtractedGo.lean", go_lean),
        ("ObservedCases.lean", obs_lean),
    ]
    for name, path in generated:
        checked_in = HERE / name
        if write_mode:
            shutil.copyfile(path, checked_in)
            print(f"Updated {name} ({path.stat().st_size} bytes).", flush=True)
        else:
            require(checked_in.is_file(), f"Missing checked-in {name}")
            require(
                path.read_bytes() == checked_in.read_bytes(),
                f"{name} drifted from mechanically generated output",
            )
            print(f"Byte-for-byte match: {name} ({path.stat().st_size} bytes).", flush=True)

    print(
        f"Projected AST extractions and {len(rust_obs)} Rust + {len(go_obs)} Go live differential observations.",
        flush=True,
    )


if __name__ == "__main__":
    main(sys.argv[1:])
