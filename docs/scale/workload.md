# Workload, resource ceilings and budgets at the launch target

The launch workload is **1,000,000 transactions per day in total** (modeled). Current ordinary private reveals fall short. At the modeled block gas ceiling, even a full block dedicated to one bundle can reserve gas for only **31 bodies**. That gives an upper bound of **89,280 per day** at the modeled mean block interval, before proof verification and execution. Actual throughput remains unmeasured.

Every figure carries one label:

- **measured**: actually run, with the machine named. Figures from the reveal benchmarks were measured on an emulated mid-range phone, not a real device, and stay labelled emulated.
- **modeled**: computed from a formula or from stated inputs, or quoted from a spec that computes it.
- **not yet established**: nobody has produced it yet; the entry names the command, hardware or decision that would.

Run `scripts/ci-gate.sh benchmark-models` to check the figures. The following commands use the launch workload by default. Add `--historical` to replay the stage-one stress workload of 10,000,000 private **and** 10,000,000 public transactions per day (modeled), with its original draft wire sizes and gas. The [stage-one verdict](stage1-verdict.md) applies to that earlier experiment.

```sh
python3 benchmarks/scale/budget.py
python3 benchmarks/scale/public_encoding.py
python3 benchmarks/scale/restore_sim.py
python3 benchmarks/scale/recursion_costs.py
python3 benchmarks/scale/throughput.py
```

The [current spec table](../spec/10-private-reveal-policies.md), [client](../../client/src/spend.rs) and [pinned node schedule](../../proofs/verification/bundle/Schedule.lean) supply ordinary reveal costs. The phone measurements and the [early recursion proxy](recursion.md) retain their original hardware, parameters and dates. For later measured batch and root costs, see [the production shape](layers-results.md#current-production-shape).

## Workload

The launch target was set on 2026-11-08 (modeled). Size each path for the full daily total so the two workload rows below represent alternative extremes.

The calculations cover ordinary private coin reveals and plain public account transactions. Data and policy transactions have different costs. The proposed public mix below also needs gas for commits and contract calls.

| Input | Value | Label |
|---|---|---|
| Private reveals a day | 1,000,000 | modeled: the founder's total, taken as the worst case where every transaction is a private reveal; a model input |
| Public transactions a day | 1,000,000 | modeled: the founder's total, taken as the worst case where every transaction is public; a model input |
| Block time | 30 s on average | modeled: the chain's target block time, an average and not a proving window |
| Blocks a day | 2,880 | modeled: 86,400 / 30 |
| Private reveals per block | about 350 | modeled: 1,000,000 / 2,880 = 347.2, taken as 350 |
| Public transactions per block | about 350 | modeled: 1,000,000 / 2,880 = 347.2, taken as 350 |

The model rounds the average to 350 total arrivals per block (modeled). Actual block intervals and counts vary. For a conservative byte estimate we also add both extremes. No launch traffic simulation offers both full streams at once.

### Public mix

The founder states the public mix. Nothing in the repository sets it yet, so each share is a proposal (not yet established), stated as a model input:

| Kind | Proposed share | Per block at the modeled 350 | Label |
|---|---|---|---|
| Plain transfers between accounts | 70% | 245 | not yet established: proposal for the founder; per-block count modeled from the share |
| Commits (Vanish), which add a commitment to the tree | 20% | 70 | not yet established: proposal for the founder; per-block count modeled from the share |
| Contract calls | 10% | 35 | not yet established: proposal for the founder; per-block count modeled from the share |

Every kind is signed by an account. The signature budget below takes every public transaction as ML-DSA-44, the smaller of the two schemes of spec 09, section 8 (modeled: the cheapest case; SLH-DSA-SHAKE-128s carries 7,890 bytes, modeled in spec 09). Contract call bodies and their gas are not yet established: they depend on which contracts launch, which the founder would state.

### Ordinary v2 costs at the pinned node

| Item | Value | Label |
|---|---|---|
| Private reveal envelope | 1,638,987 bytes | modeled from the current ordinary row of spec 10 including the type byte |
| Proof field of a reveal | 1,638,400 bytes | modeled from `proofs/src/stark.rs` |
| Non-proof part of a reveal | 587 bytes | modeled from 1,638,987 − 1,638,400 for a standalone reveal |
| Gas of a reveal | 26,614,792 | modeled from 16 × 1,638,987 + 21,000 + 370,000 |
| Maximum block gas limit | 30,000,000 | modeled from the pinned node schedule |
| Standalone reveals per block | 1, about 2,880 a day | modeled from 30,000,000 // 26,614,792 |
| Bundled reveals per block | at most 31, about 89,280 a day | modeled at 26,614,792 gas for the first body and 109,376 for each additional body |
| Aggregator payment field | none; the fixed tip goes to the block finder | modeled: spec 07 has no such field (no figure to measure) |
| Public scheme, key and signature, ML-DSA-44 | 3,734 bytes | modeled: 2 + 1,312 + 2,420 (spec 09, section 8) |
| Message cap of the base client's eth protocol | 10 MiB, 10,485,760 bytes | modeled: spec 09, section 8.4 |
| Leaf and note a wallet downloads | 412 bytes | modeled: 32-byte leaf (spec 05, section 8) and 380-byte note (spec 10, section 3.2) |
| Leaves a tree holds | 2^32 | modeled: spec 05, section 3 |

## Resource ceilings

Each ceiling is a model input with a proposed value. A proposal nothing in the repository supports is labelled not yet established, with what would set it. The phone figures below are the only ones measured so far, on an emulated phone.

### Reference phone

| Resource | Ceiling or known figure | Label and what would set it |
|---|---|---|
| Proving time, one reveal, single thread | 13.15 s warm median, 15.02 s cold median | measured on the emulated mid-range phone, not a real device (Mac Studio, Apple M5 Max, throttled Chrome), 2026-10-21, docs/benchmarks/reveal-results.md |
| Proving time, one reveal, eight threads | 4.11 s warm median, 5.20 s cold median | measured on the emulated mid-range phone, not a real device, 2026-10-23, docs/benchmarks/reveal-results.md |
| Proving time ceiling | 10 s for one reveal, cold or warm | modeled: the existing target of the reveal benchmarks, kept as the input |
| WebAssembly memory, single thread | 596.8 MiB | measured on the emulated mid-range phone, not a real device, 2026-10-21 |
| WebAssembly memory, eight threads | 630.1 MiB | measured on the emulated mid-range phone, not a real device, 2026-10-23 |
| Memory ceiling | proposed 1 GiB for the whole tab | not yet established: proposal for the founder; set by running benchmarks/web/drive-reveal.mjs on a real mid-range phone and reading the renderer's peak |
| Restore download ceiling | proposed 500 MB for a full restore, 50 MB a month to keep up | not yet established: proposal for the founder; set by a mobile data plan the founder chooses as reference |
| Restore time ceiling | proposed 10 minutes on the phone's network | not yet established: proposal for the founder; set by timing a restore on a real phone against a chain of the target size |
| Phone storage ceiling | proposed 200 MB for wallet data | not yet established: proposal for the founder |
| Real device | none run | not yet established: run benchmarks/web/drive-reveal.mjs against a real mid-range phone over remote debugging |

### Ordinary full node

| Resource | Proposed ceiling | Label and what would set it |
|---|---|---|
| CPU | 8 cores of a current desktop processor | not yet established: proposal for the founder; the node build names the reference node hardware (spec 09, section 8.2) |
| Memory | 32 GiB | not yet established: proposal for the founder |
| Bandwidth | 100 Mbit/s down, 50 Mbit/s up, sustained | not yet established: proposal for the founder |
| Storage | 4 TB solid-state disk, a year of growth with room to spare | not yet established: proposal for the founder; checked against the modeled growth in Storage and sync |
| Verification time per block | 3,000 ms | modeled: the budget spec 07 maps the 30,000,000 gas limit onto (spec 07, section 4) |

### Aggregator

| Resource | Proposed ceiling | Label and what would set it |
|---|---|---|
| Machines | 40 proving machines | not yet established: proposal; the merge budget below uses it as an input. A rough first estimate is 9 to 18 machines of 32 cores for the whole network at 1 million a day, depending on the private share; the 40 is kept as headroom until the new aggregation shape is chosen (not yet established) |
| CPU per machine | 32 cores | not yet established: proposal for the founder |
| Memory per machine | 128 GiB | not yet established: proposal for the founder |
| Bandwidth | 1 Gbit/s sustained | not yet established: proposal for the founder; at least the modeled private proof bytes per block divided by the block time |
| Storage | the full node's, plus proofs in flight | not yet established: proposal for the founder |
| Time for one merge | 0.3 s | not yet established for Ghost: the 0.303 s leanMultisig figure is leanVM merging its own proofs (192-bit binary field, Keccak as a placeholder), not Plonky3 proofs of the Ghost reveal; set by a recursion benchmark on named hardware in a later piece |

## Latency and backlog

| Input | Proposed value | Label and what would set it |
|---|---|---|
| Maximum transaction-to-inclusion delay, private | 5 minutes (10 blocks) at the 99th percentile under the target load | not yet established: proposal for the founder; measured by the throughput simulation of a later piece |
| Maximum transaction-to-inclusion delay, public | 2 minutes (4 blocks) at the 99th percentile | not yet established: proposal for the founder |
| Sustainable backlog | one hour of target load (about 41,700 private and 41,700 public, each the worst case alone) held without loss | not yet established: proposal; the count is modeled as 1,000,000 / 24 = 41,666.7 |
| Recovery after overload | back to the normal delay within one hour after a burst of twice the target for one hour | not yet established: proposal for the founder |
| Burst spare capacity | 50% above the target, sustained for an hour | not yet established: proposal for the founder |

Merge budget for one block (modeled, benchmarks/scale/budget.py, from the 0.3 s input above):

| Figure | Value | Label |
|---|---|---|
| Two-to-one merges to fold 350 proofs into one | 349 | modeled: n - 1 |
| Machine time | 104.7 machine-seconds | modeled: 349 x 0.3 s |
| Least wall time on 40 machines, all proofs at once | 2.6175 s | modeled: 104.7 / 40, a lower bound no schedule beats |
| Depth of a balanced merge tree | 9 levels, 2.7 s | modeled: ceil(log2 350) x 0.3 s |
| Wall time merging level by level on 40 machines | 4.8 s | modeled: 16 rounds of 0.3 s |

A 30 s block time is an average, not a proving window. Sustained throughput and transaction-to-inclusion delay are measured separately, with bursts, failures and backlog, in a later piece (rule 4 of designs.md); the 4.8 s above is modeled and leaves most of a 30 s block for everything else (modeled).

### Ceilings judged again at 1 million a day

Against the figures on this page (modeled, each from benchmarks/scale/budget.py):

| Ceiling | At modeled launch demand | Label |
|---|---|---|
| Block gas limit of 30,000,000 | 350 standalone reveals need 9,315,177,200 gas, about 310.506 times the limit | modeled for ordinary v2 |
| Message cap of 10,485,760 bytes | raw public signatures plus standalone private non-proof parts use 1,512,350 bytes, under the cap by 8,973,410 | modeled before bodies, framing and proofs |
| Merge time on 40 machines | met: 4.8 s level by level, against a 30 s block | modeled from the unestablished 0.3 s merge |
| Tree capacity | met: one tree of 2^32 leaves lasts 4,294.967296 days, about 11.8 years | modeled |
| Restore volume | 150,380,000,000 bytes (about 150 GB) a year of leaves and notes; the restore, phone and storage ceilings stay as proposed | modeled; judged against the phone ceilings by the restore pieces |

With the current ordinary bundle schedule, 31 bodies reserve 29,896,072 gas and 32 need 30,005,448 (modeled). Two bundles each pay the full first-body charge and cannot share that block. A wire limit of 1,408 bodies and 232 root slots are separate constraints (modeled from the [bundle checks](../../proofs/verification/bundle/README.md)). Gas is reserved even for bodies that are skipped. The [public byte comparison](public-encoding.md) and the [fleet simulation](throughput.md) isolate costs and cannot establish a sustainable rate.

## Raising capacity later

A larger bundle shape alone cannot meet the modeled target while the same gas schedule and block cap apply. Any increase in capacity would need a separate network decision and new measurements.

## Storage and sync

These figures model unaggregated ordinary reveals and raw public signatures at the launch workload.

| Figure | Value | Label |
|---|---|---|
| Private proof bytes per block | 573,440,000 (about 573 MB) | modeled from 350 × 1,638,400 |
| Private proof bytes per day | 1,638,400,000,000 (about 1.64 TB) | modeled from 1,000,000 × 1,638,400 |
| Private envelopes per day, ordinary v2 | 1,638,987,000,000 | modeled from 1,000,000 × 1,638,987 |
| Private non-proof bytes per block | 205,450 | modeled from 350 × 587 |
| Public scheme, key and signature bytes per block | 1,306,900 | modeled: 350 x 3,734 |
| Both together, before bodies, aggregate proofs or headers | 1,512,350 | modeled from 1,306,900 + 205,450 |
| Under the 10,485,760-byte message cap by | 8,973,410 | modeled |
| Gas per block for standalone reveals | 9,315,177,200 | modeled from 350 × 26,614,792 |
| Multiple of the 30,000,000 gas limit | about 310.506 | modeled |
| Leaves and notes a wallet downloads per day | 412,000,000 (412 MB) | modeled: 1,000,000 x 412 |
| Per year | 150,380,000,000 (150.4 GB) | modeled: x 365, before receipts, markers and public commits |
| Spent markers kept per year | 11,680,000,000 (11.7 GB) | modeled: 1,000,000 x 32 bytes x 365, kept forever (spec 05, "Who keeps what") |
| Days until a coin tree fills at 1,000,000 new leaves a day | 4,294.967296 | modeled: 2^32 / 1,000,000 |

Private proofs alone occupy about 573 MB per block at launch demand (modeled). Their unaggregated size exceeds the message cap.

| Input | Proposed value | Label and what would set it |
|---|---|---|
| Sustained storage growth of a full node | at most 2 TB a year | not yet established: proposal for the founder; checked against the modeled growth of the chosen designs |
| Fresh-node sync time | at most 24 hours to a node that follows the tip, on the ordinary full node above | not yet established: proposal; measured by syncing a node from a peer on a chain of the target size |
| Wallet restore volume on the phone | the phone's restore download ceiling above | not yet established: see Reference phone |

## Restore at launch demand

These modeled downloads assume a one-year-old key with 52 active pages, 1,000,000 leaves and spends per day, and the [restore experiment's assumptions](phone-results.md#restore-and-catch-up). The download includes page roots and spent markers. Header sync is separate. Even the smallest one-year download exceeds the proposed 500 MB ceiling (modeled).

| Chain age and design | Leaf and note bytes | Download bytes |
|---|---|---|
| Baseline, 1y (modeled) | 150,380,000,000 | 162,062,851,584 |
| Buckets, 1y (modeled) | 14,446,001,408 | 26,128,852,992 |
| Checkpoint, 1y (modeled) | 150,380,000,000 | 162,062,851,584 |
| Baseline, 5y (modeled) | 751,900,000,000 | 810,314,257,824 |
| Buckets, 5y (modeled) | 67,006,001,408 | 125,420,259,232 |
| Checkpoint, 5y (modeled) | 158,620,843,776 | 170,955,167,136 |

## Cost

| Input | Proposed value | Label and what would set it |
|---|---|---|
| Aggregation cost per private reveal | at most 0.1 US cents | not yet established: proposal for the founder; set by the machine-seconds per reveal from a recursion benchmark times a named cloud price |
| Node cost per transaction | at most 0.01 US cents | not yet established: proposal; the ordinary full node's monthly cost divided by its monthly transactions |
| Machine-seconds per private reveal for merging | 0.299143 s | modeled: 104.7 / 350, from the unestablished 0.3 s merge |
| Spare capacity priced in | 50% above the target | not yet established: the burst input of Latency and backlog |
| Who pays the aggregator | no field today | not yet established: a requirement of the private bundle design in designs.md |
