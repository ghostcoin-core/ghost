"""Stage proofs/ in a temporary copy, run the full symbolic AIR exporter across all 7
statements plus Poseidon2/ML-DSA tables, and compare exported Lean files byte-for-byte."""

from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOFS = HERE.parents[1]
ROOT = HERE.parents[2]

PINS = {
    "proofs/src/air.rs": "f3173cda6524e5a5365884c836c51808f78b0c0f3178547c02893a2e3addd885",
    "proofs/src/schedule.rs": "763ab813ca7aaef70b372bbec82a857f5fd1fe4d7892c767dafe99aad9d973e9",
    "proofs/src/reveal.rs": "ee86367d13ddb918f9d495ab261a0bc9358df4c34b342dbf58c44a139f2b61e9",
    "proofs/src/reveal_v2.rs": "fc37fdf32821126ed0c7f52abe59d3407dc557d80c84447874095ddd17b60b79",
    "proofs/src/data.rs": "0e81e53f7b7d8f2f7fee1d457c3e2434cac3ad41d3aff81d40431a955c15ba9e",
    "proofs/src/hold.rs": "7f96073691911f27a9349eb5dc435c940861a315315b2a1ede83275f731becca",
    "proofs/src/policy_reveal.rs": "04821517d41480b354a4643073f0a29c7664ea841c8af3a60f7cf96fc81101c5",
    "proofs/src/native.rs": "3efcb3391ce47fb58b78015d1c9fdfff1bd7b4ed4474d4fc006f5b8cefc75be7",
    "proofs/src/binding.rs": "718998a651b04bdcec218d2e9672dc3efbbd3215556d331cabc3394d206f4c72",
    "proofs/src/amount.rs": "18435107a95df68ebce96ecdf5fddde0f73b0a238e41e9a6f0e850e6b990619e",
    "proofs/src/hash.rs": "54f60c45a3afb8b2ff672b5933c4225afebcf75eccd33aaac06f14f45c61975a",
    "proofs/src/scale.rs": "a3a22260bbf8ef2fe48d43912a3b3816b8a99ca558c4c959049a585b46a3e9e2",
    "proofs/src/stark.rs": "0260e57437dbb08b915dbed4a067a11431fdd31568390ad2b4f10c0f4a21e295",
    "proofs/src/layers/mod.rs": "97b1efb262e6687f9ca2dd61be25f9cb02f1bb39572adb01ca045b20eedb123e",
    "proofs/src/layers/bundle.rs": "04d18612761d511c9d5a420c06acf96168bfe67dc4c2348e87eda660b4ba8e25",
    "proofs/src/layers/circuit.rs": "d28e1faafd990bf14bfc3175ff3ed5eae8b433d4319abee89ebc53dc44b4d913",
    "proofs/src/layers/tables.rs": "81db22a3786fa29dc835f59fb34b95356a2dc39dfb476daa1b2c59c655ca7293",
    "proofs/src/layers/verifier.rs": "02aa7c48e52349dcd66eb67b81a4eca00af0b787db26e8bafb4f804abc46ff62",
    "proofs/src/layers/poseidon2.rs": "693dd459b88da34c68beae41145f500f0bb990040e29e01e803bfef8e41b0b70",
    "proofs/src/mldsa/mod.rs": "f90451347732e57310cf362b2a2d6adf1b8e53b811bdb9822db94da5b338600b",
    "proofs/src/mldsa/chunk.rs": "ac623a7ad7afc5c3ec65290a41934fd87075a7c761f6aaa9182ea96b49b7d66e",
    "proofs/src/mldsa/tables.rs": "1b51b44f88d31c6de52518de7512eb8e3def055e01ca04426cbb6fbc90d5ef9f",
    "proofs/src/mldsa/native.rs": "01da0b3ad951d114f272824c08d79c7c6965bcb37623e65f082697811d96eb73",
}

EXPORTS = ("CircuitLayout.lean", "ScheduleSpecs.lean")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def check_pins():
    for rel, expected in PINS.items():
        path = ROOT / rel
        require(path.is_file(), f"Missing pinned source file: {rel}")
        actual = sha256(path.read_bytes()).hexdigest()
        require(actual == expected, f"Source digest changed for {rel}: expected {expected}, got {actual}")


def stage_and_run(work, write_back=False):
    check_pins()
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="ghost-circuits-stage-") as stage_tmp:
        stage = Path(stage_tmp)
        dest = stage / "proofs"
        dest.mkdir()
        for name in ("Cargo.lock", "Cargo.toml"):
            shutil.copyfile(PROOFS / name, dest / name)
        for name in ("src", "keys"):
            shutil.copytree(PROOFS / name, dest / name)
        (dest / "verification").mkdir()
        shutil.copyfile(PROOFS / "verification/RevealEquations.lean", dest / "verification/RevealEquations.lean")
        shutil.copyfile(HERE / "project_circuits.rs", dest / "src/air/project_circuits.rs")
        with (dest / "src/air/amount_check.rs").open("a") as f:
            f.write('\nmod circuits_check { include!("project_circuits.rs"); }\n')

        out_dir = stage / "exported"
        out_dir.mkdir(exist_ok=True)
        env = {
            **os.environ,
            "GHOST_CIRCUITS_OUT": str(out_dir),
            "CARGO_TARGET_DIR": str(stage / "cargo"),
            "CARGO_PROFILE_TEST_OPT_LEVEL": "0",
            "CARGO_PROFILE_TEST_DEBUG": "0",
            "CARGO_PROFILE_TEST_INCREMENTAL": "false",
        }
        res = subprocess.run(
            ["cargo", "test", "--locked", "--lib", "--", "air::amount_check::circuits_check::", "--test-threads=1"],
            cwd=dest,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            check=False,
        )
        print(res.stdout, end="", flush=True)
        require(res.returncode == 0, "Rust symbolic AIR exporter failed")
        test_line = "test air::amount_check::circuits_check::export_full_circuits ... ok"
        require(res.stdout.splitlines().count(test_line) == 1, "Exporter test did not run")

        for name in EXPORTS:
            generated = out_dir / name
            require(generated.is_file(), f"Missing exported {name}")
            target = HERE / name
            if write_back:
                shutil.copyfile(generated, target)
                print(f"Wrote {name} ({generated.stat().st_size} bytes)", flush=True)
            else:
                require(target.is_file(), f"Missing committed {name}")
                require(
                    generated.read_bytes() == target.read_bytes(),
                    f"Exported {name} disagrees byte-for-byte with committed copy",
                )
                if (work / name).resolve() != target.resolve():
                    shutil.copyfile(generated, work / name)
                print(f"Verified {name} byte-for-byte against Rust symbolic AIRs.", flush=True)


def main(argv):
    write_back = False
    args = list(argv)
    if "--write" in args:
        write_back = True
        args.remove("--write")
    if args:
        stage_and_run(Path(args[0]).resolve(), write_back=write_back)
    else:
        with tempfile.TemporaryDirectory(prefix="ghost-circuits-project-") as tmp:
            stage_and_run(Path(tmp), write_back=write_back)


if __name__ == "__main__":
    main(sys.argv[1:])
