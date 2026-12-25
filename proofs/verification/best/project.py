"""Replay the same table as the client integration test."""

from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
CLIENT = HERE.parents[2] / "client"
FILES = {
    "header_chain.rs": "7e7e4fcbc2642a1a8ac72bc000f53ab571f6e9d49910d38ecafcf591e460ffb4",
    "seal.rs": "d03c73ff713e3877b1ec5b393dc068ffbcaae213ce327e88dd2b01ced5145191",
    "confirmation.rs": "9c0d68055949c953b25f250984b20c30be097a97a88b3e819f53d357f7173aa6",
    "header_sample.rs": "b2d0dd0bf94d5d18b45aa3d0582bf623727d79e20b1aaae306a7b244d75c3ced",
    "tree_state.rs": "328c54b0af7c455cbca3fa31725dd6859894affaaeeb7784b7ed0fae98eebb1a",
}


def main():
    for name, digest in FILES.items():
        if sha256((CLIENT / "src" / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Check branch model against {name}")
    suite = (CLIENT / "tests/header_chain.rs").read_text()
    for expected in ('include_str!("../../proofs/verification/best/branches.txt")',
                     'fn retained_confirmations_across_both_replacements()'):
        if suite.count(expected) != 1:
            raise SystemExit("Missing client branch comparison")

    offsets, parents, works = [0], [0], [0]
    paths, active, rows = [[0]], [0], []
    for line in (HERE / "branches.txt").read_text().splitlines():
        if line.startswith("#"):
            continue
        key, parent, seconds, gain, offset, work, removed, added, winner = map(int, line.split())
        if key != len(paths) or not 0 <= parent < key or not 0 <= winner <= key or seconds < 1:
            raise SystemExit("Invalid fixture order")
        parents.append(parent)
        offsets.append(offset)
        works.append(work)
        paths.append(paths[parent] + [key])
        best = paths[winner]
        depths = ["none"] * len(paths)
        for index, item in enumerate(reversed(best), 1):
            depths[item] = f"some {index}"
        if removed:
            kind = f".replace {removed} {added}"
        elif added == 1:
            kind = ".append"
        elif added == 0:
            kind = ".side"
        else:
            raise SystemExit("Invalid extension")
        rows.append(f"⟨{active}, {paths[parent]}, {key}, {best}, {kind}, {gain},\n    [{', '.join(depths)}]⟩")
        active = best
    if len(rows) != 12:
        raise SystemExit("Incomplete replay")
    print("import ObservedBranch\n\nnamespace Ghost.Best\n")
    for name, data in (("offset", offsets), ("previous", parents), ("total", works)):
        print(f"def {name} (i : Id) : Nat := ({data}[i]?).getD 0")
    print("\ndef store (n : Nat) : Store :=\n  ⟨0,n,fun x => n + offset x,previous,fun x => n + 1 + total x⟩")
    print("\ndef replay : List Observation := [\n  " + ",\n  ".join(rows) + "]")
    print("\nend Ghost.Best")


if __name__ == "__main__":
    main()
