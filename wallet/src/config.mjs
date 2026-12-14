// The wallet's two settings, kept in one place for a reviewer.

// The web app origins whose requests the wallet answers, and the only
// origins it posts to: where the web app is hosted (app.specter.cash, and
// its first address, which still serves the same app).
export const WEBAPP_ORIGINS = Object.freeze(["https://app.specter.cash", "https://ghost-webapp-alpha.vercel.app"]);

// The chain ids the wallet signs for: the public test network the hosted web
// app runs on, 6777972 (ghost-node params/ghost/testnet.go, TestNetChainID;
// webapp/src/rpc.mjs, PUBLIC_CHAIN_ID), and the internal network, 7777001.
// The launch id is added by the change that launches it.
export const CHAIN_IDS = Object.freeze([6777972n, 7777001n]);

// Pinned genesis hashes for public networks (matching webapp/src/header.mjs
// NETWORKS). On a pinned chain, any signing or Guard request carrying another
// genesisHash is refused before any screen.
export const GENESIS_HASHES = Object.freeze({
  6777972: "0x55e21eefc811cd2a463619c39284ded25eec129124ce02a6326f864bcc3e03eb",
});

// Consensus header-chain parameters for pinned public networks (matching
// webapp/src/header.mjs NETWORKS), used by the wallet's embedded WASM
// verifier to authenticate Guard coin tree roots against PoW headers.
export const NETWORK_PARAMS = Object.freeze({
  6777972: Object.freeze({ blockTime: 30, halfLife: 3600, startDifficulty: 16384, minDifficulty: 4096, futureDrift: 30 }),
});

// System account for PQ key registration (ghost-node GhostKeyRegistryAccount).
export const KEY_REGISTRY_ACCOUNT = "0x67686f737400000000000000000000000000000b";

// Ghost Guard, by chain id (as a decimal string). The wallet trusts these and
// nothing an app sends: a Guard commit goes only to the chain's coin commit
// entry, and the wallet makes, spends and names Guard coins only of the
// chain's Guard policy, its address and code hash. The coin commit entry is
// the native account "ghost" then 5 (ghost-node, params/ghost/privaccounts.go,
// CommitEntryAddress). Checked against ghost-node at 853ca88786fe, the commit
// whose public test network the web app pins: CommitEntryAddress is one
// constant for every network, and TestNetGenesis (params/ghost/testnet.go,
// chain id InternalNetChainID + 1 = 6777972) allocates nothing and sets no
// other entry, so the public test network's is the same address.
export const COMMIT_ENTRIES = Object.freeze({
  6777972: "0x67686f7374000000000000000000000000000005",
  7777001: "0x67686f7374000000000000000000000000000005",
});
// The Guard address and code hash are not final (spec 10, section 15, item
// 4), so no chain has one yet and every Guard request is refused until the
// change that deploys Guard adds it here, as
// { address: "0x...20 bytes", codehash: "0x...32 bytes" }.
export const GUARD_POLICIES = Object.freeze({});
