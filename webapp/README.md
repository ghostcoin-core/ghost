# Specter web app

A web app for committing and revealing SPECTER with the link between the two hidden on chain (amounts, timing and network address can still give it away, and one block holding a transaction is neither final settlement nor privacy; see [privacy under attack](../docs/research/privacy-under-attack.md)): connect a quantum-safe wallet, **Vanish**
SPECTER into a new Phantom Key, **Summon** any amount of a key's coin to the
connected wallet, and **Claim** a received key's coin to a new key. It is plain ES
modules with no framework and no npm dependencies, on top of the client
library, which runs in a background worker as WebAssembly.

A new Phantom Key is 24 words (it can also be shown as 21 groups of digits),
and every coin's commit carries its own random salt, so the key keeps about
128 bits of strength even against a quantum search. You type a key as its words
(any case, spaces or hyphens between them) or as its 21 groups of digits.
Digits of any other count are refused, a key whose check fails is refused
before anything is derived from it, and a wrong word
is named by its position, never corrected.

**Experimental.** Nothing here has been audited. Do not use it for anything
of value.

The design, the node methods it calls and its limits are in
[docs/webapp.md](../docs/webapp.md).

## What it never does

- It stores no key or secret: not in the browser, not in a file, not in a
  cookie, not on a server. A key exists only in the page's memory for the
  step that needs it. The key image is drawn in the page and saved only when
  you press the button. Copying a key or saving its image is a convenience,
  never the only backup: a new key is sent only after you type three of its
  words back.
- It never creates, restores or sees a wallet. You connect one with
  **Connect wallet** (top right); the wallet keeps the account's key and
  asks you to approve each Vanish. The connection is not remembered: after a
  reload you connect again.
- It uses no elliptic-curve key and offers no wallet that signs with one.
  Ghost accounts are quantum-safe: their key is ML-DSA-44, and every commit
  is a quantum-safe account transaction (type 0x52). The one wallet listed
  is the Ghost pop-up wallet (`wallet/`, with its own README): a site on its
  own origin, `https://wallet.specter.cash`, that keeps the
  account key, opened in a pop-up and asked over `postMessage`
  (`src/popup-wallet.mjs`) for its two requests, `ghost_getAccount` and
  `ghost_signTransaction`. The page posts only to the wallet's origin and
  reads replies only from that origin and the window it opened; the wallet
  shows each request and asks you to approve it. The page holds no seed,
  words or key for it either.
- It downloads no proving key. The prover needs none: the statement is
  built into the WebAssembly module, which proves in a background worker.
- Wallet RPCs use the chosen endpoint. For public payments, even with
  a local node, both configured public nodes must also agree on the
  recent block. Each sees the visitor's network address. The extra reads
  name only the network and public blocks. The
  connected wallet signs the coin commit. Before sending it, the page
  verifies the signature against the network and checks the sender, nonce,
  fees, gas limit, destination, amount, empty access list and entire commit
  payload against its own copy of the request. It checks the returned hash
  against the same signed bytes. If verification fails, the page sends
  nothing. A wallet that holds the signing key can still act independently.
- It takes no confirmation on the endpoint's word. The background worker
  keeps a header chain for the page and checks every header's difficulty
  and RandomX seal from the start this build pins for the network, keeping
  the chain with the most work; a chain that fails the check shows no
  confirmations. The headers it checked are saved in the page's own
  IndexedDB (public header fields only, never a key), so a later visit
  re-links them to the start, checks everything but their seals again, and
  checks seals only for the new headers; with no storage, or a saved header
  that does not re-link, it checks every header again. The start is a
  mandatory current checkpoint of the public test network. A missing
  checkpoint stops payments. Each deployment serves an updated one as
  `pin.json`. See [checkpoint verification](../docs/webapp.md#checkpoint-verification).
- Both elapsed time and height must stay within a 1,024-block window.
  The tip must be recent, with enough verified work since the checkpoint.
  The public readings must agree at every shared height, including up to
  two blocks above the selected tip. They expire after 30 seconds and
  require a selected tip at most 330 seconds old. The additional blocks
  confer no depth. The two services share an operator. A verified inclusion
  is provisional and can be reversed. The page cannot establish settlement.
- For a pending coin payment or reveal, the page checks the approved
  transaction and its successful receipt in one selected block. It reads
  EIP-1186 proofs of the parent’s public coin tree account and 36 storage
  slots. It verifies these against the parent’s state root, reconstructs
  the parent’s coin root, and applies the block’s verified appends in order
  to obtain the child’s coin root. Missing evidence leaves the payment
  unconfirmed. A displaced payment can remain pending while the page
  cannot establish its inclusion on the new branch.
- On the public network, recovery starts at the checkpoint if the coin
  tree, lookup index and marker set all have their initial roots. Otherwise
  the worker follows parent hashes back to such a header in batches of
  up to 256. It checks each height and header hash against the child.
  This adds no work or confirmations to the checkpoint.
- From that header through the selected tip the page checks the receipts
  of each block against its header. It rebuilds the coin trees and spent
  markers in order, checks each coin and marker root and verifies notes and
  salts before trying a key. It requests no tree pages, tags, markers or
  coin positions. Missing or inconsistent evidence leaves the balance
  unknown. A changed tip requires fresh checks before sending or retrying.
- For full-size trees the page keeps immutable public block records for
  the session. Each worker call covers at most 256 blocks. A batch closes
  at 1 MiB of accumulated data, so the last block can take it over that threshold.
  The worker verifies the full sequence before opening notes. It checks the
  same batches in order during opening. It tracks a single local path
  for the newest unspent match and checks it against the chosen root
  before proving.
- Batching limits individual requests. The first read, public record
  storage and marker state still grow with history since the first coin.
  This can reach genesis. A browser with insufficient storage may be
  unable to recover a balance.
- On refresh, the page can reuse a checked prefix for the same open key.
  It checks that both the previous tip and the block two heights below
  it are still on the selected branch. It checks the last two blocks
  again, followed by every new block. It also repeats the public
  agreement check before opening any notes. The worker keeps public
  tree and marker state. The page keeps the matching records and one
  path in memory until the holder closes or replaces the key.
- A branch change or a missing prefix requires fresh reconstruction.
  Recent matches, new matches, spends of previously live coins and
  rollover can require another local pass over the saved public records.
  The network reads stay independent of which notes opened.

## Build it yourself

You need `rustup` and `sha256sum`. The build pins Rust 1.99.1, the version
CI uses, for the single-thread module, and the nightly
`nightly-2026-08-13` (a 1.99 nightly, the same compiler line; later
nightlies panic while compiling Plonky3) with its `rust-src` component for
the threaded module (build.sh installs that one when it is missing):

```sh
rustup toolchain install 1.99.1 --profile minimal --target wasm32-unknown-unknown
rustup toolchain install nightly-2026-08-13 --profile minimal --component rust-src --target wasm32-unknown-unknown
webapp/build.sh
```

The script fetches only the crates `webapp/wasm/Cargo.lock` pins, builds the
two WebAssembly modules offline with `--locked` and with every local path
remapped (`--remap-path-prefix`), copies the page into `webapp/dist`, and
writes `webapp/dist/SHA256SUMS` with one line per file.

- `ghost_webapp_wasm.wasm`, the single-thread module, with SIMD.
- `ghost_webapp_wasm_threads.wasm`, the threaded module: the same crate with
  its `threads` feature (the proofs crate's `parallel` prover), built with
  SIMD, threads and atomics on a shared memory, and the standard library
  rebuilt for them (`-Z build-std`). The background worker loads it when the
  page is cross-origin isolated and the device has more than one core, and
  runs up to 8 prover threads, itself and one Web Worker for each of the
  others (`src/threads.mjs`, `src/thread.mjs`); otherwise, or when it does
  not start, it loads the single-thread module. Both prove the same
  statements with the same configuration.

The hosted site requests `Document-Isolation-Policy: isolate-and-require-corp`
on the page and workers. It keeps `Cross-Origin-Embedder-Policy: require-corp`
and `Cross-Origin-Opener-Policy: same-origin-allow-popups` so the wallet on
its own origin can answer the page (`vercel/config.json`). A browser that
grants isolation this way can use multiple cores to make the proof. When
the worker does not have cross-origin isolation or shared memory, the
single-thread module still works. Both paths wait for confirmation from
the holder before making and sending a reveal.

## Check a build

Run `webapp/build.sh` at the same commit in two separate checkout directories.
Compare their `webapp/dist/SHA256SUMS` files with `cmp`. Both modules and
every static file should be byte for byte identical. Use the same
`GHOST_PIN_FILE` for both builds, or leave it unset for both.

Cargo can put the checkout path and the platform that runs a dependency's
build script into its crate identifier. The release script sets
`RUSTC_WRAPPER` to [release-rustc.sh](wasm/release-rustc.sh). For WebAssembly
only, it sets the compiler's crate metadata from the package name, version
and enabled configuration flags. This keeps different builds of the same
package distinct, including those used by the threaded standard library.
The script also remaps source paths, including the host architecture in
the nightly compiler's path. Start with a clean checkout when verifying a
release.

## Check the hosted site

The hosted page is built from `main` by
[`deploy-webapp.yml`](../.github/workflows/deploy-webapp.yml). Start at the
commit of the published deployment. The one network input to a release
is `pin.json`. It can change between deployments of the same commit.
Check that pin against the test network before using it for the comparison.
The pin checker verifies the header seals. Each publishing run extends
a previously verified checkpoint. The commands below independently start
from genesis, which takes longer than opening the hosted app.

For releases with provenance, the publishing workflow attests the manifest
before deploying the same static build. Verify the manifest against GitHub
and a source commit you reviewed independently. A valid attestation connects
the bytes to a workflow run. It does not certify the workflow or guarantee
that a hosted page stays unchanged. The hosted app and the wallet use
separate deployment environments. Access restrictions and independent
reviewers must be configured on the repository.

See the [publishing checks](../.github/hosting/README.md) for the full
manifest and serving configuration, the environment pin and the live file check.

Run the following in Bash from the repository root. It compares the published
list with an independent build, then fetches only the paths in the local
build and checks the bytes served for each. Stop on any difference. If a new
deployment arrived during the check, repeat with its commit and pin.

```bash
set -euo pipefail
site=https://app.specter.cash
published=$(mktemp -d)
curl -q -fsS "$site/pin.json" -o "$published/pin.json"
cargo build --release --locked --manifest-path client/Cargo.toml --features parallel-headers --example check_pin
node webapp/scripts/make-pin.mjs --check "$published/pin.json"
GHOST_PIN_FILE="$published/pin.json" webapp/build.sh
curl -q -fsS "$site/SHA256SUMS" -o "$published/SHA256SUMS"
gh attestation verify "$published/SHA256SUMS" --repo ghostcoin-core/ghost \
  --signer-workflow ghostcoin-core/ghost/.github/workflows/deploy-webapp.yml \
  --source-ref refs/heads/main --source-digest "$(git rev-parse HEAD)" \
  --deny-self-hosted-runners
cmp webapp/dist/SHA256SUMS "$published/SHA256SUMS"
while read -r _ file; do
  curl -q -fsS --create-dirs "$site/$file" -o "$published/$file"
done < webapp/dist/SHA256SUMS
(cd "$published" && sha256sum -c SHA256SUMS)
curl -q -fsS "$site/" | cmp webapp/dist/index.html -
```

## Run it

Serve `webapp/dist` over HTTP from any static file server (a module worker
does not start from a `file:` page), for example:

```sh
python3 -m http.server --directory webapp/dist 8080
```

and open `http://localhost:8080`. The page has the **Connect wallet** button
top right and one card with two tabs, **Vanish** (an amount box, the
connected wallet's balance and Max, and the Vanish button) and **Summon** (a
box to paste a key, then an amount box and the Summon button). Connect
wallet opens the wallet list, which holds one wallet, **Specter wallet**: it
opens the pop-up wallet in its own window (when the browser blocks the
pop-up, as in-app browsers do, the panel asks you to open the page in your
browser). Once
connected, the button shows the account's short address, and its popover
the full address, the balance, Refresh and Disconnect. While no wallet is
connected the main buttons read "Connect wallet" and open that list.
Vanish then steps through three
screens in the card. **Save your Phantom Key** shows the 24 words.
**Check your key** asks for three words. A wrong answer sends nothing.
Vanish asks the connected wallet to approve the commit. A rejection
sends nothing. **Included · provisional** identifies the last checked
block. Check again reads the same transaction. Close, switching tabs
or closing the page clears the key.

Summon opens the pasted key, asks the user to confirm the amount and
payout address and shows three steps during submission. Making your
proof, Sending to the network and Checking inclusion follow the actual
work. **Included · provisional** shows the last checked payment and
the remaining balance if available. A fork can change that result.
Check again rechecks it without paying twice. Close, switching tabs or
closing the page clears the key. Claim has no visible control in
this layout; its code stays. The footer holds the experimental warning and
two small panels: **About**, on what the app keeps and sends, and
**Network**. Under **Network**, the endpoint defaults to
the default local node. The hosted copy allows that node and the two
configured public endpoints. Use a self-hosted copy without a baked-in
checkpoint to enter another endpoint. The node must allow requests
from the page's origin.
On load, while no endpoint is typed, the page asks
`http://127.0.0.1:8545` once for its `rpc_modules` (no parameters, no
cookie, nothing else). A node that lists the `ghost` module is used as is,
and Network shows "Node in use: Your Specter node"; nothing is set or stored.
Anything else, or no answer within 1.5 seconds, and the page tries the
two public test-network nodes listed in `webapp/src/rpc.mjs`
(`PUBLIC_ENDPOINTS`), in order, Spark then the seed node: a node is used only if its `eth_chainId` is 6777972
within 4 seconds. Network then shows "Node in use: Public test node", with
a line on what such a node sees, and the endpoint box shows its URL. Every
answer of a public node goes through the same header-chain seal and
difficulty checks and receipt checks as any endpoint's. When none answers,
the page stays on the default endpoint. In both cases Network shows a
**Run a node** block with a link to the verification guide at
get.specter.cash. A local check on macOS and Linux requires a trusted
checker, public keys and separately verified release details. It never
runs the downloaded installer. The node found stays for the page load; if a public
node later stops answering, the next request that fails moves the page to
the next public node in the list that answers (one pass, no polling). Every
request gives up after 30 seconds, so a request held by the browser (as
Chrome's local network access prompt can hold one) fails instead of
hanging the page. A typed endpoint is never replaced. The page never looks
again until it is reloaded. The commit entry address is a setting next to it; it
defaults to the internal network's, `0x67686f7374000000000000000000000000000005`.

## Test it

```sh
cargo build --release --locked --target wasm32-unknown-unknown --manifest-path webapp/wasm/Cargo.toml
node --test --test-timeout=1200000 webapp/test/
node --test --test-timeout=1200000 webapp/test/words-key.test.mjs webapp/test/salted-coin.test.mjs webapp/test/words-flow.test.mjs
```

The tests need Node 24 (older versions cancel the tests that wait on
`AbortSignal.timeout`). `webapp/test/` loads every `*.test.mjs` in that
folder; CI's webapp-unit jobs run the same files in parallel shares
(`node --test --test-shard=<i>/<n> webapp/test/*.test.mjs`) against modules
built once by its webapp-wasm job, named by `GHOST_WEBAPP_WASM` and
`GHOST_WEBAPP_TEST_DEPTH_WASM`.

The last three cover the words key (new keys, typed keys, a swapped word
refused, an old 12- or 24-group key refused, a coin restoring from its words
or its digit view) and the salted coin (the 446-byte commit of version
`0x0003` with its 380-byte note and the key's lookup tag, the salt read back beside the leaf, a
salted coin revealed and claimed).

`webapp/test/header-chain.test.mjs` checks the page's header chain: chains
with seals that are not valid or with a wrong difficulty refused with no
confirmation, and a lighter competing chain refused with the heavier one
kept. `webapp/test/flow.test.mjs` drives the flow controller through Vanish (a
wrong save check of three words that sends nothing, then a right one), a partial Summon and a
Claim, with the real prover in a `worker_threads` worker speaking the browser
worker's messages, against a scripted stand-in for the node's JSON-RPC that
verifies every proof and records every request. The tests connect the
tests' wallet, a connector in `webapp/test/support/env.mjs` that signs with
a fixed test seed in the worker's message interface: the only place a seed
is held. `webapp/test/wallet-connect.test.mjs` checks the transaction
fields as the wallet gets them (0x hex, read back the same) and drives the
flow with a connected wallet (a rejection that sends nothing; an answer from
another account, or whose hash is not its envelope's, is never sent). `webapp/test/popup-wallet.test.mjs` drives the pop-up
wallet connector against the wallet's own logic through a stand-in for
`window.open` and `postMessage` (replies from another origin or window
ignored, Reject or a closed pop-up as 4001 with nothing signed, a blocked
pop-up, and the hosted wallet's origin). Set `GHOST_WEBAPP_WASM` to
test another build of the module, for example
`webapp/dist/ghost_webapp_wasm.wasm`.

`webapp/test/vanish-screens.test.mjs` needs no build: it reads the page and
`app.mjs` as text and runs the Vanish screens against a stand-in page and
flow (the wording, a wrong check word that sends nothing, the right words
that send, and Done or a tab switch that drops the key).
`webapp/test/summon-screens.test.mjs` does the same for Summon: the paste
box and its plain errors, the amount checks, the reveal paid to the
connected wallet's address, the three steps, Done with the rest or an empty
key, Done or a tab switch that drops the key, and the Connect wallet list
with the Specter wallet as its one entry.

To run the same flow against a real node, build ghost-node's `geth` at the
pinned commit and point the real-node test at it:

```sh
GHOST_NODE_GETH="$(webapp/scripts/build-node.sh)" \
  node --test --test-timeout=3600000 webapp/test/e2e/real-node.test.mjs
```

It needs `git`, Go and a C compiler for the node, and prints
`SKIP: GHOST_NODE_GETH is not set` when the variable is unset. The pinned
commit (`webapp/test/e2e/NODE_COMMIT`) takes the salted 446-byte commit of
version `0x0003` with its lookup tag, serves 23-item headers, stores every note as 380 bytes (a reveal's 156-byte
remainder note zero-padded) and serves each leaf's salt and note back.

To prove recovery with every project-run host blocked (an independent node
synced from peers only, a clean device given only digits, a reorganisation
during recovery), run `scripts/recovery-blackout.sh`; see
[docs/recovery-test.md](../docs/recovery-test.md).
