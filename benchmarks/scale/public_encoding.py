"""Public transaction byte bounds against the 10 MiB message cap.

Two encodings of the signing part of a public transaction, beside one block's private
non-proof parts and the private aggregate proofs:

- raw: every transaction carries its ML-DSA-44 scheme ID, public key and signature,
  2 + 1,312 + 2,420 = 3,734 bytes (spec 09, section 8);
- proof: a public root lists bindings, and each binding transaction also
  carries its own binding and scheme. The historical proposal counted one
  binding and no scheme or root header.

Only byte costs are modeled. Public bodies, block headers and RLP framing
are excluded. Wire byte counts say nothing about proving time, admission
or successful execution.

Usage: python3 benchmarks/scale/public_encoding.py [--historical]
"""

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import budget  # noqa: E402


def for_workload(workload):
    """Keep the historical draft envelope distinct from ordinary v2 bundles."""
    historical = workload.get("historical", False)
    return {
        # Adding both launch extremes bounds bytes for any one mix.
        "public_per_block": workload["public_per_block"],
        "private_per_block": workload["private_per_block"],
        "public_auth_bytes": workload["public_auth_bytes"],
        "message_cap_bytes": workload["message_cap_bytes"],
        # Stage one counted a full non-proof part per reveal. Ordinary v2
        # shares a typed header and carries only the body for each reveal.
        "private_non_proof_bytes": (budget.private_non_proof_bytes(workload)
                                    if historical else budget.BUNDLE_BODY_BYTES),
        "private_bundle_header_bytes": 0 if historical else budget.BUNDLE_HEADER_BYTES,
        "private_bundle_proof_bytes": workload["private_proof_field_bytes"],
        # One private bundle per aggregator as a byte estimate only.
        "private_bundles_per_block": 3,
        # Public binding from the original encoding proposal.
        "account_bytes": 20,
        "key_identity_bytes": 32,
        "transaction_hash_bytes": 32,
        # A current block has at most one public root with a 16-bit count.
        # This models only the wire format, irrespective of prover limits.
        "verification_proof_bytes": workload["private_proof_field_bytes"],
        "verification_header_bytes": 0 if historical else 1 + 2 + 8 + 2,
        "binding_copies": 1 if historical else 2,
        "binding_scheme_bytes": 0 if historical else 2,
        "verifications_per_proof": 3_500 if historical else 2 ** 16 - 1,
        "single_root": not historical,
        "verification_proof_seconds": None,
    }


INPUTS = for_workload(budget.INPUTS)


def _get(inputs, key):
    return (INPUTS if inputs is None else inputs)[key]


def private_non_proof_bytes(inputs=None):
    return (_get(inputs, "private_per_block") * _get(inputs, "private_non_proof_bytes")
            + _get(inputs, "private_bundles_per_block") * _get(inputs, "private_bundle_header_bytes"))


def private_aggregate_bytes(inputs=None):
    return _get(inputs, "private_bundles_per_block") * _get(inputs, "private_bundle_proof_bytes")


def binding_bytes(inputs=None):
    """Bytes one transaction keeps on chain when its signature is replaced by the proof."""
    return _get(inputs, "account_bytes") + _get(inputs, "key_identity_bytes") + _get(inputs, "transaction_hash_bytes")


def public_bytes_per_binding(inputs=None):
    return binding_bytes(inputs) * _get(inputs, "binding_copies") + _get(inputs, "binding_scheme_bytes")


def public_root_bytes(inputs=None):
    return _get(inputs, "verification_proof_bytes") + _get(inputs, "verification_header_bytes")


def transfer_gas(name):
    """Intrinsic gas of one plain ML-DSA-44 transfer under the pinned schedule."""
    if name == "raw":
        return 21_000 + 16 * budget.INPUTS["public_auth_bytes"] + 3_000
    if name == "proof":
        return 21_000 + 16 * (2 + 1_312)
    raise ValueError(f"unknown public encoding {name}")


def verifications_per_block(inputs=None):
    """ML-DSA verifications the proofs of one block must prove: one per public transaction."""
    return _get(inputs, "public_per_block")


def proofs_per_block(inputs=None):
    proofs = -(-verifications_per_block(inputs) // _get(inputs, "verifications_per_proof"))
    if _get(inputs, "single_root") and proofs > 1:
        raise ValueError("a block can only carry one public root")
    return proofs


def raw_public_bytes(inputs=None):
    return _get(inputs, "public_per_block") * _get(inputs, "public_auth_bytes")


def proof_public_bytes(inputs=None):
    """Binding bytes of every transaction plus the verification proofs."""
    return (_get(inputs, "public_per_block") * public_bytes_per_binding(inputs)
            + proofs_per_block(inputs) * public_root_bytes(inputs))


def variant(name, public_bytes, inputs=None):
    cap = _get(inputs, "message_cap_bytes")
    with_private = public_bytes + private_non_proof_bytes(inputs)
    total = with_private + private_aggregate_bytes(inputs)
    headroom = cap - total
    per_tx = _get(inputs, "public_per_block")
    return {
        "variant": name,
        "public_bytes": public_bytes,
        "with_private_non_proof": with_private,
        "with_aggregate_proofs": total,
        "message_cap_bytes": cap,
        "fits": headroom >= 0,
        "headroom_bytes": headroom,
        # What every public transaction may still spend on its body, headers and framing
        # included, for the block to stay under the cap.
        "body_bytes_per_transaction": float(Fraction(headroom, per_tx)) if per_tx > 0 and headroom > 0 else 0.0,
    }


def raw(inputs=None):
    return variant("raw ML-DSA-44", raw_public_bytes(inputs), inputs)


def proof(inputs=None):
    out = variant("signature replaced by a proof", proof_public_bytes(inputs), inputs)
    out["binding_bytes"] = binding_bytes(inputs)
    out["proofs_per_block"] = proofs_per_block(inputs)
    out["verifications_per_block"] = verifications_per_block(inputs)
    out["proving_seconds"] = _get(inputs, "verification_proof_seconds")
    return out


def public_capacity(name="raw", inputs=None):
    """Public transactions a block can carry under the cap, before bodies, beside the private
    non-proof parts and the aggregate proofs."""
    room = _get(inputs, "message_cap_bytes") - private_non_proof_bytes(inputs) - private_aggregate_bytes(inputs)
    if name == "raw":
        return max(room // _get(inputs, "public_auth_bytes"), 0)
    if name != "proof":
        raise ValueError(f"unknown public encoding {name}")
    # Each verification proof covers verifications_per_proof transactions.
    per = _get(inputs, "verifications_per_proof")
    root = public_root_bytes(inputs)
    each = public_bytes_per_binding(inputs)
    if _get(inputs, "single_root"):
        return min(per, max(room - root, 0) // each)
    groups, rest = divmod(max(room, 0), per * each + root)
    return groups * per + max(rest - root, 0) // each


def report(inputs=None):
    lines = [
        "| Variant | Public bytes | With the private non-proof parts | With the aggregate proofs too | Fits under the cap | Headroom | Body bytes a transaction may add |",
        "|---|---|---|---|---|---|---|",
    ]
    for v in (raw(inputs), proof(inputs)):
        lines.append(
            f"| {v['variant']} | {v['public_bytes']:,} (modeled) | {v['with_private_non_proof']:,} (modeled) "
            f"| {v['with_aggregate_proofs']:,} (modeled) | {'yes' if v['fits'] else 'no'} (modeled) "
            f"| {v['headroom_bytes']:,} (modeled) | {v['body_bytes_per_transaction']:,.2f} (modeled) |"
        )
    p = proof(inputs)
    lines += [
        "",
        f"Bytes per binding: {p['binding_bytes']:,} (modeled)",
        f"Public bytes per transaction besides the fixed root: {public_bytes_per_binding(inputs):,} (modeled)",
        f"Verification proofs a block: {p['proofs_per_block']:,} (modeled)",
        f"ML-DSA-44 verifications to prove a block: {p['verifications_per_block']:,} (modeled)",
        f"Public byte ceiling before gas and bodies, raw: {public_capacity('raw', inputs):,} (modeled)",
        f"Public byte ceiling before gas and bodies, proof: {public_capacity('proof', inputs):,} (modeled)",
        "Seconds to prove a block's verification proof: "
        + ("not yet established" if p["proving_seconds"] is None else f"{p['proving_seconds']:,} (input)"),
    ]
    return "\n".join(lines)


def main(argv=None):
    workload = budget.workload_args(__doc__.splitlines()[0]).parse_args(argv).workload
    inputs = for_workload(workload)
    print(budget.workload_label(workload))
    if not workload.get("historical"):
        print("This bound adds both extremes. The three assumed bundles exceed the block gas limit.")
        for name in ("raw", "proof"):
            gas = transfer_gas(name)
            print(f"Plain {name} transfer gas {gas:,}. Gas ceiling for an all-public block "
                  f"{workload['block_gas_limit'] // gas:,} (modeled).")
    print("Public bodies, block headers and framing are excluded.")
    print(report(inputs))
    return 0


if __name__ == "__main__":
    sys.exit(main())
