# Header time, difficulty and work

A client can only compare branches fairly if its header arithmetic agrees
with the node. For example, a lag of minus one second gives a fixed-point
exponent of −19. Rounding toward zero would give −18. This check keeps
the signed rounding, the 256-bit difficulty and the time window together.

## What Lean checks

The statements are about the two published parameter sets. Lag is the
header time minus genesis time minus the scheduled seconds at its height.
The inequalities below include their endpoints. Genesis uses its separate
starting difficulty.

| Seconds per block | Last lag at maximum difficulty | First lag at minimum difficulty |
| --- | ---: | ---: |
| 30 | −831,600 s | 25,200 s |
| 60 | −828,000 s | 28,800 s |

- For every positive height, increasing the timestamp never increases
  required difficulty. At a fixed timestamp, increasing a positive
  height never lowers it. This includes every signed division,
  polynomial rounding, power-of-two boundary and clamp. `exactLimits`
  proves both directions for the thresholds above. One second before
  either floor the difficulty is 131,098. At the floor it is 131,072.
- A time is admissible precisely when it exceeds the parent's, is less
  than 2^63 and is at most 30 seconds ahead of the clock. Guarded
  subtraction and saturating addition agree. `strictHistory` and
  `heightFits` bound the length of an extension by elapsed seconds.
  `earliestLatest` bounds all admissible difficulty values for the
  next header. Two machines with different clocks may disagree on time.
- `signedWidth` covers unsigned 64-bit genesis time, height and header
  time. `splitExponent`, `subFraction` and `maskedFraction` connect
  arithmetic right shift, subtraction and the client's low-bit mask.
  `multiplierRange` bounds the factor between 65,536 and 131,071.
- `exactNodeTarget` and `exactClientTarget` show that both target
  expressions agree with the mathematical target. The early return,
  wide shifts and narrowing cannot change it. `clientArithmetic`
  composes long division, multiplication with carry, the individual
  shifted words and final division. `uniqueResult` constructs the
  eight output words whenever the wide path is needed.
- `noWrap` checks the four-word addition including the two carries in
  each limb. An addition too large to represent is refused. For a
  retained, accepted branch, `minimumWork` bounds total work below by
  starting work plus the number of extensions times the minimum
  difficulty. The starting checkpoint is an input to this result.

## How to reproduce it

From the repository root, run `scripts/check-ledger.sh` with Lean 4.24.0,
Go 1.26.9, Rust 1.99.1 and Python 3. A local node Git repository containing
the selected commit can be supplied as the only argument. For the
separate client initialization test run the following command.

```sh
cargo test --release --locked --manifest-path client/Cargo.toml \
  --test header_chain published_profiles_start_at_the_genesis_difficulty
```

The check uses a temporary export of the pinned node and a Go test
overlay. It records coefficients, profiles, signed intermediates and
actual outcomes. `project.py` checks the source hashes and compiles the
unchanged arithmetic section of the Rust client with overflow checks on.
It compares the two profiles on 88 positive-height difficulty inputs, including
the seconds around each bound, large shifts and extreme unsigned inputs. It compares the client time expression with 14 time
cases in each profile. Lean checks each distinct time case and all 92
node difficulty records, including four genesis records. The client
uses a separate genesis initializer. The Rust integration test
`published_profiles_start_at_the_genesis_difficulty` exercises that path
for both profiles, including adjacent incorrect difficulties. The model's
height-zero branch represents that initializer. Only positive heights go
through the Rust adjustment comparison. Four negative controls must fail. This procedure
does not run a miner.

The sources are pinned and the arithmetic models are written by hand.
The word proofs use mathematical unsigned values for the operations
on each limb. The division model consumes bits from the top, using a
full 256-bit remainder and the shifted-out bit. It assumes correct
individual bit reads and wrapping subtraction. The comparisons check the
executables on the recorded inputs. Compiler correctness is assumed. These results cover the specified
header fields. They do not authenticate a checkpoint, evaluate a seal,
bound the cost of a reorganization or guarantee finality.
