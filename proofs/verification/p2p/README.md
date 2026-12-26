# Quantum-safe P2P transport, discovery, peer bans, and public RPC limits

This Lean 4 package proves security and resource-bound invariants of the
node's P2P transport (`p2p/qsconn`), peer discovery (`p2p/qsdisc`),
peer-ban tracking (`eth/peerban.go`, `eth/handler.go`, `eth/handler_eth.go`,
`eth/peerset.go`, `core/txpool/proofcheck.go`), and public RPC limits
(`internal/ethapi/ghostlimit.go`, `internal/ethapi/api.go`, `eth/filters/`),
pinned to `ghost-node` commit `ea9114e96796523c091832ed48d0504ce16c0474`.

## What the proofs cover

* [AST-projected layout](P2PLayout.lean) (`project.go`): parses the Go AST
  of 18 SHA-256-pinned node source files to extract protocol sizes, domain
  tags, discovery caps, peer-ban thresholds and LRU capacities, and RPC
  rate/filter bounds, while asserting key guard statements in place.
* [Hybrid handshake and record framing](Handshake.lean): proves that
  `qsconn` session establishment requires both ML-KEM-768 and X25519 shared
  secrets plus valid ML-DSA-44 (`0x0001`) peer authentication bound to the
  transcript and dialled node ID. Proves prefix-free domain tag injectivity,
  distinct protocol tags, disjoint initiator-to-responder and
  responder-to-initiator session keys, sensitivity of both keys to either
  shared secret or any transcript field, single-use handshake and sticky
  failure enforcement, 32-bit overflow-free record bounds, and strict
  `(epoch, counter)` uniqueness with nonce wraparound prevention via
  rekeying every `2^20` records.
* [Quantum-safe discovery and amplification caps](Discovery.lean): proves
  packet decode bounds (`1..1280` bytes, at most `16` neighbors with IPv4
  or IPv6 addresses), strict 2x amplification ceiling and cookie/proof
  gating on `findnode` responses, routing-table bucket count (`17`), live
  entry (`<= 16/bucket`, `<= 272` total), replacement (`<= 10/bucket`,
  `<= 170` total), and self-exclusion invariants across arbitrary
  insert/remove/refresh/failure traces, sliding-window verification start
  budgets (`1024` total, `768` remote, `64` per source, preserving `256`
  slots for local lookups) with per-key cooldown, pending ping partitioning
  (`512` total, `448` remote, `32` challenge, `32` local reserve), and
  cookie-reserve token bucket protection against forged packets.
* [Peer ban tracker and handler enforcement](PeerBan.lean): proves bounded
  LRU capacity, key uniqueness, and oldest-entry eviction; proves loopback
  addresses map to no subnet key and never subnet-ban sibling loopback
  peers while non-loopback subnets do ban sibling peers; proves invalid
  signature strike threshold (`2` within `10m`), stale-strike reset,
  exponential backoff (`15m`, `30m`, capped at `60m`), and immediate
  failed-proof bans (`3` charged failures across heads); proves
  `ErrProofUnsupported` (including caught verifier panics) never increments
  strikes; proves mixed batches cannot mask a proof-drop ban behind an
  invalid signature strike; and proves banned untrusted peers are refused
  across `eth` and `snap` in both arrival orders without leaking pending
  `snap` registrations.
* [Public RPC rate and filter limits](RpcLimits.lean): proves namespace
  isolation between `ethReads`, `ghostReads`, and `ghostRestoreReads`,
  concurrency and per-source LRU capacity bounds across arbitrary traces,
  exact token-bucket debt lower bounds and single-instant spend ceilings,
  `X-Forwarded-For` proxy isolation (non-loopback callers ignore forwarded
  headers; loopback proxies trust only the final entry), inclusive log
  query block span `<= 2,000`, log result count `<= 10,000` across
  streaming, single-block, and pending paths, and active polling filter
  count `<= 256` across all four filter constructors.
* [Live Go overlay agreement](P2PCases.lean) (`record_test.go`,
  [P2PRows.lean](P2PRows.lean)): runs live `go test -mod=readonly -count=1
  -overlay` against the pinned `ghost-node` tree, checking 26 compiled
  runtime constants and 58 live behavioral observations against the Lean
  models in the kernel.

## Reproduce

With `lean` (4.24.0), `go`, and `python3` on `PATH` and a read-only checkout
of `ghost-node` at commit `ea9114e96796523c091832ed48d0504ce16c0474`:

```sh
WORK=$(mktemp -d)
python3 -B proofs/verification/p2p/project.py <ghost-node-dir> "$WORK"
python3 -B proofs/verification/p2p/check.py "$WORK"
rm -rf "$WORK"
```

## Scope and assumptions

* Cryptographic hardness of ML-KEM-768, X25519, ChaCha20-Poly1305,
  ML-DSA-44, SLH-DSA/ML-DSA, SHA3-256, SHAKE256, Keccak-256, and
  HMAC-SHA256 is assumed rather than proved in Lean; key-schedule theorems
  model hash and XOF primitives as injective functions over domain-separated
  inputs.
* The Lean models abstract Go concurrency, lock scheduling, timers,
  floating-point refill rounding in token buckets, socket I/O, and memory
  allocation; Go-level concurrency and wire encoding are exercised through
  the pinned node test suites and the live Go test overlay rather than
  formally verified at the Go semantics level.
* All theorems compile with `-DwarningAsError=true`, contain no `sorry`,
  `admit`, `native_decide`, or custom axioms, and depend only on Lean's
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
