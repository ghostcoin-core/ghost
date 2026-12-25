import assert from "node:assert/strict";

import { concat, toHex } from "../../webapp/src/bytes.mjs";
import { COMMIT_DATA_BYTES, COMMIT_DATA_VERSION } from "../../webapp/src/flow.mjs";
import { createWallet, vaultStore } from "../src/wallet.mjs";
import { fakeIndexedDB, scriptedUi, spyGhost, spySubtle, testRandom, until } from "./fakes.mjs";

export const APP = "https://app.example";
export const COMMIT_DATA_BYTES_ARR = concat([COMMIT_DATA_VERSION, Uint8Array.from({ length: COMMIT_DATA_BYTES - 2 }, (_, i) => (i * 7 + 3) & 0xff)]);
export const PARAMS = {
  chainId: "0x76aae9",
  genesisHash: `0x${"ab".repeat(32)}`,
  nonce: "0x3",
  maxPriorityFeePerGas: "0x3b9aca00",
  maxFeePerGas: "0xb2d05e00",
  gasLimit: "0x1df78",
  to: `0x67686f7374${"0".repeat(28)}05`,
  value: "0xde0b6b3a7640000",
  data: toHex(COMMIT_DATA_BYTES_ARR),
};
export const ACCOUNT = { id: 1, method: "ghost_getAccount" };
export const RECEIVE = { id: 4, method: "ghost_newReceiveAddress" };

// A wallet with fresh stand-ins; `ask(message)` posts it as the opener on
// APP and resolves with the reply.
export function testWallet(ghost, { ui = scriptedUi(), credentials = null, idb = fakeIndexedDB() } = {}) {
  const random = testRandom();
  const spy = spyGhost(ghost);
  const subtle = spySubtle();
  const opener = {
    sent: [],
    postMessage(data, origin) {
      opener.sent.push({ data: structuredClone(data), origin });
    },
  };
  const wallet = createWallet({ ghost: spy, store: vaultStore(idb), ui, subtle, credentials, random, origins: [APP], opener });
  async function ask(data, { origin = APP, source = opener } = {}) {
    const before = opener.sent.length;
    wallet.onMessage({ data, origin, source });
    await until(() => opener.sent.length > before);
    const reply = opener.sent.at(-1);
    assert.equal(reply.origin, APP, "the reply goes to the web app's origin only");
    return reply.data;
  }
  return { wallet, ask, opener, ui, idb, random, spy, subtle };
}
