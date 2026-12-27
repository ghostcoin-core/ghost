# Ghost: locked outline

Locked 2026-10-13. Details for each section are worked out separately and do not change this outline unless noted. Updated 2026-10-17: the core value proposition (founder decision), the base client and EVM decision, the founder decisions, and a data milestone. Updated 2026-10-20: quantum-safe accounts from genesis and one security target for every part of Ghost (founder decision; [spec 09](spec/09-quantum-safe-accounts.md)).

## Context
This is a rebuild of a system that previously ran on a public testnet under the name Specter. The old code is used as reference only (see "Reference: old Specter code"). Its audits were all done by AI, not an outside firm, and nothing here relies on them.

## Goal
A public, open-source **commit and reveal system for data** with no privileged protocol administrator. Any kind of information can be committed privately and later revealed under rules the chain enforces. GHOST is the coin that runs the chain, and it is one type of data the system handles.

## Core value proposition
Decided by the founder on 2026-10-17.

**Quantum-safe bearer commit and reveal for any data, with no administrator.** Commit anything and get digits that are the only authority over it. Reveal it, spend it or prove you hold it, under rules the chain enforces. Crypto is the first type of data and the first demo; data commitments are part of the core from block one, not a later add-on.

Fixed requirements of the core:
1. **Only the holder can act.** No administrator, miner, committee or time-lock can reveal or take a commitment.
2. **Quantum-safe throughout.** Hash-based proofs only, never wrapped in elliptic-curve proofs, and quantum-safe accounts, wallets and node transport from genesis, all held to one security target of at least NIST Category 1 ([spec 09](spec/09-quantum-safe-accounts.md)).
3. **No cryptographic link between commit and reveal,** shown by the linkage test. The test checks that no value is shared; it does not show resistance to matching by amount, timing or network address (see [privacy under attack](research/privacy-under-attack.md)).
4. **Two kinds of reveal:** a one-time reveal that uses the commitment up, and a repeatable proof of holding.
5. **Rules fixed at commit** (for example time windows or destinations), enforced on reveal.

Claims we make, and claims we never make:
- The chain can prove a commitment **has not been revealed**. It can never prove nobody has **viewed** its contents: the author, and anyone the digits are shown to, can read them off the chain.
- A Phantom Key controls authority and access. Data that has been shown can be copied; the key does not control the bytes after that.
- On Vanish, GHOST is burned and no longer exists on the blockchain: if supply is 500 and 100 is vanished, 400 GHOST exist on the chain. What remains is a bearer authorization to mint new GHOST. The chain keeps a public count of mint authority still outstanding, so a summon can never mint more than was burned.

**Current focus: build the core technology** (founder, 2026-10-17). That means the commit and reveal proof statements, the trees and tree states in headers, the native private transaction, Phantom Key derivation, and their integration into the proof-of-work node, proven by the coin lifecycle (first milestone) and the data lifecycle (second milestone). Nothing outside the core is built until both milestones pass: no mining pool, no web app beyond a minimal demo, no ecosystem tooling, and no new features. Anyone may build such things on top of Ghost themselves.

Directions examined and set aside on 2026-10-17, with reasons in [decision 0002](decisions/0002-core-value-proposition.md): delegation trees as the core, unforkable agents, digital originals, self-acting data (research only, no launch dependency), one-way bridges from other chains, and sealed audit reports.

## Positioning
- General data architecture; the coin is the first demo.
- Launched by open proof of work with no allocation to anyone.
- Designed for post-quantum security within a defined threat model.
- Built for an era of AI agents: the chain is the root of trust, and agents verify proofs between themselves at machine speed.

## Design principles
- **Rigid money, flexible data.** The coin rules stay small and heavily reviewed, and everything else is built to be extended.
- **Build from existing, reviewed components.** Nothing is written from scratch where a proven implementation exists. No new cryptography is invented.

## Foundation
- **Base:** settled on 2026-10-17. A maintained fork of Go Ethereum's proof-of-work code from Core-Geth at a pinned commit, with RandomX replacing Etchash. See [decision 0001](decisions/0001-base-client.md).
- **Taken off the shelf:**
  - the EVM, networking and storage from the base;
  - the RandomX reference implementation in the node. The light client uses a Rust port checked against it ([spec 08](spec/08-randomx-seal.md));
  - an existing open-source hash-based prover and verifier;
  - standard hashes and standard encryption;
  - standard EVM wallet interfaces (JSON-RPC), with transactions signed under a quantum-safe scheme ID ([spec 09](spec/09-quantum-safe-accounts.md)).
- **Necessarily custom, and where review effort goes:**
  - the commit and reveal statements;
  - the coin accounting and origin rule;
  - the native private transaction and its fee formula;
  - how Phantom Key digits derive everything else;
  - the RandomX mining integration.
- **Dependencies** are pinned to specific versions, licence-checked and updated deliberately.

## Names
- **Chain and coin:** Specter (formerly Ghost), with specter.cash as the single home.
- **Protocol actions:** Commit and Reveal.
- **App labels:** "Vanish" and "Summon," for the coin only.

## Core protocol
1. **Data first.** The generic data commitment is the base, and the coin is a special case with extra rules.
2. **In the chain from block one:** the coin tree, the data tree, one-time reveal and proof of holding.
3. **One commitment format with a type tag.** It contains a secret, a separate reveal secret, random blinding, a version and type, a content fingerprint, and an optional rule. Coin commitments add the amount.
4. **Commit:** record a commitment in a tree on the chain.
5. **Reveal:** there are two kinds.
   - **One-time reveal:** prove you hold the key and use the commitment. The chain publishes a one-time marker and rejects any repeat on the canonical chain.
   - **Proof of holding:** show you hold a commitment without using it up, repeatably, on or off the chain.
6. **Tree states in every block header,** so a proof can be verified from headers alone without running a full node.
7. **Showing contents** happens off the chain, in a way that never gives the other party the ability to reveal.
8. **Two trees,** one for coins and one for data, each with room for about four billion commitments and a defined rollover.
9. **Historical tree states** on the canonical chain stay valid for showing membership. A one-time reveal also checks that the commitment is unused, its rule allows it, and the fee is current.
10. **Proofs are bound to their purpose,** so a captured proof cannot be replayed. A proof of holding is bound to the verifier, the chain and a challenge the verifier chooses.
    - **Tagged hashing.** Every use of a hash (commitment, marker, tree node, note key) carries its own explicit tag, so a value from one use can never be passed off as another.
    - **Shared tree state.** A wallet proves against a recent, widely shared tree state, never the one its own commit created, because that value would appear in both transactions and link them.
11. **Encrypted note.** A small note stored with the commitment lets the key recover its own details. It is encrypted with a key derived from the digits.
12. **Later layers.** Custom contract rules on data, granting access, delegation and revocation.

## Phantom Keys
- **What it is:** the digits returned on commit. They control that commitment and its continuing remainder.
- **Bearer object:** whoever holds the digits controls it fully, and the first to reveal wins. There is no recovery and no admin override.
- **Format:** 24 words from the 2,048-word list, a 256-bit secret with a built-in check: quantum-safe, about 128 bits of strength even against a quantum computer, and a length people already write down by hand. The same key can be shown as 21 groups of four digits for those who prefer digits. Keys already issued as twelve groups of four digits (about 146 bits of secret, about 73 against a quantum search) or as 24 groups still restore unchanged.
- **Generation:** always by the app from a secure random source.
- **The digits are all you need.** Everything else is derived from them.
- **Delivery:** a key reaches another person outside the chain.
- **No master number and no receiving address** in version one.

## Coin rules
- **Origin.** Coin commitments arise only from authorized issuance, conversion of public balances, or value-conserving reveal of existing coin commitments. A data commitment can never create money.
- **Burn and mint.** Public GHOST is burned on commit and minted on reveal. No custodian holds a reserve.
- **Amount bound at commit.** The chain itself ties the amount burned to the amount inside the commitment. A user can never commit a hash claiming more than was burned.
- **No mint authority for contracts.** Only the chain's own reveal rule mints. No contract address is ever authorized to mint.
- **Partial reveals.** Any amount up to the balance after fees can be revealed, any number of times. Each reveal creates a fresh commitment for the remainder.
- **Remainder key.** The same Phantom Key controls the remainder by default, with a new key as an option.
- **Conservation is proven on every reveal.**
- **Public accounting** tracks value entering and leaving the hidden set. It is a backstop, not a detector of counterfeits inside the set.
- **Rules on GHOST.** There are none in the first milestone. Afterwards a short fixed list is added (time lock, expiry, restricted destination), with defined carry-over into remainders and claims.

## Transactions and fees
- **Public transfers:** ordinary EVM transfers, signed by a quantum-safe account ([spec 09](spec/09-quantum-safe-accounts.md)).
- **Commit:** a normal transaction from a public account, visible.
- **Reveal:** a native private transaction with no account. The proof is the authorization.
- **One private shape:** one commitment in, an optional public amount out, and one remainder commitment.
- **Base fee:** set by the chain's formula and burned, as on Ethereum.
- **Tips:** public transactions keep Ethereum's optional tip to the miner. Private transactions carry a fixed tip set by formula, identical for every private transaction at that moment.
- **Fee privacy:** the base fee and tip are taken from the commitment inside the proof, never chosen by the user, and every private transaction has an identical size and shape.
- **Privacy claim.** The chain does not expose links between a commitment and its reveal. Destinations, amounts, timing and network data can still correlate.

## Data storage
- The chain holds commitments plus the small encrypted note.
- The data itself lives wherever the user chooses. The chain does not guarantee the file stays available.

## Cryptography
- **Proofs:** hash-based zero-knowledge proofs with no trusted setup, from an existing library.
- **Hash inside proofs:** the most-studied one that meets the speed target, chosen from prototype measurements. The tree uses the same hash, native to the proof system; the two are one decision.
- **Never wrapped.** The hash-based proof is verified natively by the chain. It is never wrapped inside an elliptic-curve proof to shrink it, which would bring the quantum weakness back.
- **Privacy mode on.** The proof library's zero-knowledge mode is confirmed enabled in the shipped configuration.
- **No proving-key download.** Hash-based proofs need none. The old app made users download a 370 MB key.
- **Speed requirement:** 10 seconds or less in a browser on named reference hardware. The proof system is revisited if this is not met.
- **Boundary:** ordinary accounts can never authorize the reveal of a commitment.
- **Ordinary accounts:** quantum-safe from genesis. They sign with ML-DSA-44 (FIPS 204), with SLH-DSA (FIPS 205) defined by scheme ID; every secp256k1 transaction type is refused, addresses stay 20 bytes, and wallet accounts come from a wallet seed kept apart from Phantom Keys. See [spec 09](spec/09-quantum-safe-accounts.md).

## Extension points
1. Version tags on every commitment, proof and transaction.
2. Application-defined commitment types.
3. A general proof checker for developer-written statements, which can never stand in for the coin's checks.
4. Cryptographic schemes identified by ID, with safe migration.
5. The EVM for general public logic.

## Agent readiness
- **Off-chain proof of holding** is the agent-speed feature: agents verify each other's proofs in milliseconds against block headers, with no transaction.
- **Commitments as capabilities:** keys, permissions, budgets and credentials. A one-time reveal is a single-use ticket.
- **Programmatic keys and an SDK** are provided alongside the human formats.
- **Delegated, scoped authority** is to be demonstrated through the general proof checker.

## Consensus and mining
- **Consensus:** plain proof of work from block one.
- **Algorithm:** RandomX with a unique configuration and salt.
- **Block time:** a target of 30 seconds, with 60 seconds as the fallback if testing shows too many wasted blocks.
- **Block reward:** the whole reward goes to the miner who finds the block. Nothing is diverted.
- **To specify:** difficulty adjustment, starting difficulty, timestamp rules, and behaviour when mining power drops.
- **Settlement:** probabilistic.

## Supply and emission
- **Starting supply:** zero.
- **Main emission:** a smooth per-block decline from about 6.92 GHOST, halving every two years, sized on 21 million GHOST. It is never described as a cap. About 20.4 million is issued before the tail begins, and total issuance passes 21 million at about year 13.
- **Starting reward:** about 6.92 GHOST per block at 30-second blocks (exactly 6.92356).
- **Pace:** 29% in year one and 75% by year four.
- **Tail:** 0.2 GHOST per block forever, about 210,000 GHOST a year (1% of 21 million). It begins when the declining reward reaches 0.2 GHOST, at about year 10 (founder decision, 2026-10-17; exact figures in [the consensus and emission spec](spec/06-consensus-and-emission.md)).
- **If the block time changes,** per-block figures scale so yearly amounts stay the same.

## First product
A web application where a user connects a supported EVM wallet and commits and reveals GHOST with no value on chain that links the two. Public amounts, timing and network address can still link them, and a block holding a transaction is not final settlement and not privacy ([privacy under attack](research/privacy-under-attack.md)).

- **Vanish:** a commit. It returns a Phantom Key.
- **Summon:** a reveal of any available amount to any address.
- **Claim:** a reveal that moves the remaining value, minus the fee, to a new key. A received key shows as unclaimed until this settles.
- **Paying with a key:** showing someone the digits.
- **No key storage.** The app creates and displays a key, and the user copies it, writes it down or downloads it as an image. To use a key, the user enters the digits.
- **Proofs** are made in the browser, in a background worker.
- **Save check:** before a commit is sent, the user re-types a few groups of the key to show it was recorded.
- **Distribution:** the app is also available as a verifiable build people can run themselves, with a choice of network endpoint.

## First milestone
One complete lifecycle with plain GHOST, tested adversarially:

1. Commit and receive a Phantom Key.
2. Partially reveal it, several times.
3. Claim the remainder to a new key.
4. Restore the current remainder from the digits alone on a clean device, without leaking a value that ties the sequence together.
5. Reject a second reveal.
6. Recover after a chain reorganisation.
7. Pass the linkage test: pull the raw commit and reveal transactions and assert no value appears in both, apart from a whitelisted shared tree state. Run it across three hops (commit, partial reveal, reveal of the remainder), and show the test fails against a deliberately linked design.
8. Handle the boundary cases:
   - a full reveal;
   - a zero-amount claim;
   - a fee that uses the whole balance;
   - two competing reveals.

## Second milestone: data lifecycle
The same lifecycle with a data commitment, using the same commitment format, trees and Phantom Keys as the coin:

1. Commit a file or secret and receive a Phantom Key. The data itself stays off the chain, encrypted under a key derived from the digits; nothing that unlocks it is written to the chain.
2. Prove holding repeatedly, bound to the verifier and a fresh challenge, without using the commitment up.
3. Reveal it once and reject a second reveal.
4. Restore from the digits alone on a clean device.
5. Pass the linkage test for data commitments.
6. Revoke: the holder uses the commitment up, after which proofs of holding fail.

## Later
- Built-in rules on GHOST.
- Sending hidden GHOST to someone not present.
- Combining keys.
- Further data applications.
- Swaps with Bitcoin.

## Launch
- **Source-only launch (2026-12-27).** Publish the node source, reproducible build instructions and signed source record. Operators build and choose their own revision. Anyone can mirror the source or repeat the checks later. No outside approval is required. Official installers and downloadable apps are deferred.
- The founder announces the frozen source, mining instructions, build record, peers and start rule together. Check the initial difficulty against measured mining capacity.
- **No public test network period.** The main network is where the public finds bugs, and it is labelled experimental at launch. Internal test networks are used during development only.
- **Mining software:** publish solo mining instructions with the verified source. Defer the one-command installer with other binary distribution.
- **Solo mining** works before launch day. Ghost builds no mining pool; anyone may run their own (founder decision, 2026-10-17).
- There is no premine, no treasury and no founder allocation.
- The founder and anyone else can join on the same terms. Block zero pays nothing. Mining rewards begin at block one.
- Block zero embeds a recent Bitcoin hash. It could not have been built before that Bitcoin block was known.
- **Public release order.** Publish before the cutoff and before the Bitcoin anchor is known. There is no fixed waiting period. Stop if the release is late, if a clean build differs from the signed record, or if the node and reference program disagree on genesis. See [spec 06](spec/06-consensus-and-emission.md#81-what-the-claim-is).
- **Miner safety:** verify the chosen source revision independently and compare rebuilds before running. Any future official installer or app must pass the separate binary release and signature checks.

## Maintenance
- The founder is the first maintainer. The repository sits under a neutral project name, and maintainers are added as contributors earn it.
- Maintainers can publish software. They have no power over the chain.
- Every release is signed and rebuildable, and the code is mirrored in more than one place.

## Upgrades and incidents
- Anyone can propose a change publicly. It takes effect at a set block height only if miners and node operators run the new software.
- Vulnerabilities are reported privately to the maintainers, fixed, released, and disclosed once most of the network has upgraded.
- Existing commitments have a defined path to survive or migrate.

## Community and funding
- There are no bug rewards at the start. A voluntary miner-funded treasury may form later.
- There is no budget for paid work. Nobody is paid to build or review.

## Review approach
- All review is done with AI, with no paid audit.
- Reviews use a different AI model from the one that wrote the code, so the two do not share blind spots.
- The custom parts get adversarial tests and written properties that must always hold (for example, value in equals value out).
- The code is public from the first commit, with an open invitation for anyone to review it.
- The main network is labelled experimental at launch.

## Technical starting picks
These are starting points. Each is confirmed or changed by the work named beside it.

| Detail | Starting pick | Settled by |
|---|---|---|
| Base client | Settled: a maintained fork of Go Ethereum's proof-of-work code from Core-Geth at a pinned commit, with RandomX replacing Etchash. See [decision 0001](decisions/0001-base-client.md). | Decision 0001 |
| Proof library | Settled: Plonky3 at a pinned revision, over BabyBear with a degree-8 extension and FRI at blowup 2^4 with 62 queries, Keccak-256 commitments, zero-knowledge mode on, verified natively and never wrapped in an elliptic-curve proof. It meets the post-quantum rule of [spec 09, section 4.1](spec/09-quantum-safe-accounts.md) at >= 128 proven classical and >= 64 proven quantum bits (Johnson regime, grinding counted at half); earlier 43-query "128 conjectured" figures rested on the up-to-capacity proximity-gap conjecture disproved in November 2025 (ePrint 2025/2046) and are no longer relied on. See [decision 0003](decisions/0003-proof-system.md). | Decision 0003 |
| Hash inside proofs | Settled: Keccak-256, inside proofs and in the trees, chosen over Poseidon2 as the more studied hash that meets the 10-second target. See [decision 0003](decisions/0003-proof-system.md). | Decision 0003 |
| Private transaction | A new transaction type alongside Ethereum's existing ones | The specification |
| Key derivation | Every secret derived from the digits with standard hashing | The specification |
| Difficulty adjustment | Per-block adjustment using a proven design | Simulation on a private test network |
| EVM features | Settled: Frontier through Shanghai (no withdrawals), London's burned base fee, and Cancun's execution parts. See [decision 0001](decisions/0001-base-client.md). | Decision 0001 |
| Decimals and addresses | 18 decimals, standard `0x` addresses | No work needed |

## Starting point
- The old Specter code is not recovered and is not used. Everything is built fresh.
- The code lives in a new GitHub organization named for Ghost, set up by the founder.

## Reference: old Specter code
The old Specter code is not part of this repository. File paths below are relative to the root of the old code.

**Why it is reference only:** each old reveal publicly named the commitment it spent, so commit and reveal were linked on the chain. The proof statements must be redesigned, not ported.

**Worth reading when writing the specification:**
- `circuits/circom/lib/nullifier.circom`, `lib/commitment.circom`: marker construction, and reusing the same secrets with fresh blinding for the remainder.
- `circuits/circom/redemption.circom` lines 125-166: conservation arithmetic and the full-reveal case.
- `contracts/src/core/CommitRevealVault.sol` lines 482-599: the order of checks on a reveal.
- `docs/security-audit-2026-06-09.md` lines 470-488: the list of binding mistakes to avoid.
- `docs/plans/route1-postquantum-unlinkable.md`: the earlier plan for hash-based proofs, with its feasibility test and traps.
- `contracts/test/Audit*.t.sol`: test ideas.
- `webapp/src/components/vanish/VanishPreview.jsx`, `components/summon/SummonChangePreview.jsx`, `BlurredSecret.jsx`, `SummonInput.jsx`: the save-before-send flow and key entry screens.

**Do not carry over:**
- The amount, tree position or any extra secret inside the key. The old key was about 34 groups of digits.
- The same remainder blinding derived on every partial reveal.
- A guessed tree position for the remainder.
- Fetching every commitment one call at a time to rebuild the tree in the browser.
- A public sender paying the fee on reveal.
- Any service that receives a user's secrets, or any operator who posts tree states.
- Owner-swappable verifiers, pausable contracts, and mint rights granted to a contract address.
- Passphrase-protected key variants, which allowed offline guessing.

**Old proving speed:** no measurements exist. The app's own text said "10 to 30 seconds," and the August plan recorded about 28 seconds.

## Founder decisions
- **Public identity:** decided. The founder will appear under a pseudonym.
- **Legal review:** decided. The founder knowingly skipped it.
- **Core value proposition:** decided 2026-10-17 (see "Core value proposition").
- **Quantum-safe everywhere GHOST is held:** decided 2026-10-20, after a model-based audit. Ghost launches with quantum-safe accounts and wallets, not only quantum-safe Phantom Keys, and every part of the system is held to one security target of at least NIST Category 1. The specification the build tickets follow is [spec 09](spec/09-quantum-safe-accounts.md).

## Scope of work order
1. Base client survey and choice (done).
2. Proof benchmark in a browser against the 10-second target.
3. The lifecycle specification, covering coin and data commitments.
4. The first milestone: one full commit, reveal and claim cycle with GHOST, tested adversarially.
5. The second milestone: the same lifecycle with a data commitment.

## Licence
- **Our own code** (proof statements, web app, SDK, mining tools): dual MIT and Apache 2.0.
- **Node:** follows the chosen base, a fork of Core-Geth, so it is LGPL and GPL, kept in a separate node repository. See [decision 0001](decisions/0001-base-client.md).

## Before any launch date
1. The lifecycle specification and first milestone.
2. A threat model.
3. Measurements of proving time, verification cost, chain growth and mining behaviour.
4. An AI review of the custom parts by a model other than the one that wrote them.
5. Legal review: knowingly skipped by founder decision.

## Out of scope
- Phantom Swarm.
- Stake and finality layers.
- Sub-second settlement.
