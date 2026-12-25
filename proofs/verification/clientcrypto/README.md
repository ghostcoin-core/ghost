# Client Cryptography Verification

Formal Lean 4 proofs and live Rust checks for the Ghost client library's domain
separation, Phantom Key encodings, and encrypted note framing.

## Results

- [ClientCryptoLayout](ClientCryptoLayout.lean) holds every domain separation
  tag (all 41 `ghost/*` labels in `client/src/` plus the 3 Guard/Policy tags in
  `proofs/src/hash.rs` called by `note.rs` and `guard.rs`) and exact key,
  account, commitment, capsule, nonce, and note constants extracted directly
  from the pinned Rust source files.
- [DomainSeparation](DomainSeparation.lean) proves that all 44 domain tags are
  non-empty printable ASCII under 256 bytes, pairwise distinct, and raw
  prefix-free; that length-prefixed framing (`tag.length :: tag ++ payload`)
  uniquely determines tag and payload; and that no two distinct derivation
  roles or indices (`i ≠ j`) produce the same hash preimage across key secrets
  (`s`, `r`, `b_i`, `k_note`, `k_data`), words vs. digits key checks, 3-byte
  nonce prefixes vs. 16-byte lookup tags, coin vs. data fingerprints,
  commitments, and markers, wallet-seed vs. Guard secret vs. plain/rescue
  account derivations, Guard override vs. action tags, and account address
  derivation (including unifying rescue scheme `0x0004` with `0x0003` while
  staying disjoint from plain scheme `0x0001`).
- [KeyEncoding](KeyEncoding.lean) models both the 24-word (256-bit secret plus
  8-bit check, 11 bits per word over the 2,048-word list) and 21-group
  (80 secret decimal digits plus 4-digit check group) encodings. It proves
  complete round-trip bijectivity for all 256-bit secrets, equivalence of the
  word and digit views, uniqueness of the 8-bit word check, deterministic
  rejection of any checksum corruption or single-bit checksum flip, guaranteed
  non-recovery of the original secret under any single-bit flip in the 264-bit
  word block, rejection of out-of-range digit secrets (`≥ 2^256`) and retired
  12-group (48-digit) / 24-group (96-digit) legacy formats, exact entropy
  widths, and mutual exclusion between Phantom Keys and wallet seeds.
- [NoteFraming](NoteFraming.lean) proves exact round-trip serialization of
  128-byte v2 fields and 224-byte capsules (empty v0 and policy v1 up to
  64-byte params), exact 380-byte fixed wire length for every tree note
  (v3 coin empty, v3 coin with Guard policy, v3 data of any content length, and
  zero-padded v2 reveal remainders) giving zero length side-channel, exact
  446-byte commit payload width, injective 40-byte associated data, exact
  12-byte nonce framing (`3`-byte derived prefix `++` `9`-byte random suffix),
  disjointness of the nonce-prefix and lookup-tag labels, bucket-bit bounds,
  exact finite tuple counting (`fallingFact N q`), and the universal
  combinatorial birthday upper bound
  `2 * N * (N ^ q - fallingFact N q) ≤ q * (q - 1) * N ^ q` instantiated at
  `N = 2^72`.
- [ClientCryptoCases](ClientCryptoCases.lean) checks the live observations in
  [ClientCryptoRows](ClientCryptoRows.lean) captured from `ghost-client` via
  [driver.rs](driver.rs), covering key word/digit round-trips, bit-flip
  rejections, fixed 380-byte note lengths, bucket bit counts, and account
  scheme mapping.

## Scope and Assumptions

The Lean 4 kernel checks the algebraic, framing, encoding, and combinatorial
properties using only the standard axioms (`propext`, `Classical.choice`, and
`Quot.sound`), with `-DwarningAsError=true` and zero `sorry`, `admit`, custom
`axiom`, or `native_decide`.

The following remain outside the formal model and are assumptions:

- Cryptographic strength of SHA3-256, SHAKE256, Keccak-256, SHA-256,
  ChaCha20-Poly1305 (RFC 8439), ML-DSA-44, and SLH-DSA-SHAKE-128s.
- Entropy quality and independence of the caller or operating-system CSPRNG
  used for Phantom Keys, wallet seeds, commitment salts, action salts, and the
  9-byte random nonce suffix.
- Correctness of the Rust compiler, third-party cryptographic crates, constant
  memory zeroization on drop, and surrounding wallet/node transport logic.

## Reproduction

Run both commands from the repository root with Lean 4.24.0, Python 3, and
Rust/Cargo on `PATH`:

```bash
work=$(mktemp -d)
python3 -B proofs/verification/clientcrypto/project.py "$work"
python3 -B proofs/verification/clientcrypto/check.py "$work"
rm -rf "$work"
```

`project.py` verifies SHA-256 digests of all 17 pinned Rust and wordlist source
files, audits `client/src/` for any unmodeled `ghost/*` domain strings,
regenerates `ClientCryptoLayout.lean`, runs the staged `driver.rs` integration
test against `ghost-client` to regenerate `ClientCryptoRows.lean`, and requires
exact byte-for-byte agreement with the checked-in copies. `check.py` compiles
all Lean modules with strict warnings, checks the exact theorem set and axioms,
and verifies all 12 negative controls are rejected by the kernel.
