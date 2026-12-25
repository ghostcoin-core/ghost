// The Ghost pop-up wallet as a connector of wallet-connect.mjs: a small
// static site on its own origin (wallet/ in this repository) that keeps the
// account's ML-DSA-44 key, opened with window.open and asked over
// postMessage. The page reads only messages from the wallet's origin and
// from the window it opened, and posts its requests to that origin only.
// The wallet shows each request in its own window and answers once the
// user approves it there; closing the window turns the request down
// (code 4001). Each request first focuses the wallet's window, and the
// page's Show wallet button focuses it again (show()).

import { fromHex } from "./bytes.mjs";
import { MAX_SIGNED_COMMIT_BYTES, USER_REJECTED, WalletRejected, snapTransaction } from "./wallet-connect.mjs";

export const POPUP_WALLET_ORIGIN = "https://wallet.specter.cash";
export const POPUP_WALLET = { id: "ghost-popup-wallet", name: "Specter wallet" };
// The JSON-RPC code the wallet answers a request it does not know with.
export const METHOD_NOT_FOUND = -32601;

// The browser refused to open the wallet's window, as in-app browsers do.
export class PopupBlocked extends Error {
  constructor() {
    super("the browser blocked the wallet window: open this page in your browser and try again");
    this.name = "PopupBlocked";
  }
}

// `win`: the page's window; `origin`: the wallet's origin; `pollMs`: how
// often the window's closed flag is read.
export function popupConnector({ win = globalThis, origin = POPUP_WALLET_ORIGIN, pollMs = 250 } = {}) {
  let popup = null;
  let ready = null;
  let markReady = null;
  let timer = null;
  let address = null;
  let nextId = 1;
  const pending = new Map();

  function onMessage(event) {
    if (!popup || event.source !== popup || event.origin !== origin) return;
    const m = event.data;
    if (!m || typeof m !== "object") return;
    if (m.ready === true) return markReady();
    const asked = pending.get(m.id);
    if (!asked) return;
    pending.delete(m.id);
    if (m.error) asked.reject(Object.assign(new Error(String(m.error.message)), { code: m.error.code }));
    else asked.resolve(m.result);
  }

  // The window is gone: every open request is turned down.
  function lost() {
    win.clearInterval(timer);
    win.removeEventListener("message", onMessage);
    popup = null;
    for (const asked of pending.values()) asked.reject(Object.assign(new Error("the wallet window was closed"), { code: USER_REJECTED }));
    pending.clear();
  }

  // Opens a wallet window and watches it until it is closed.
  function openWindow() {
    const w = win.open(`${origin}/`, "_blank", "popup,width=420,height=720");
    if (!w || w.closed) throw new PopupBlocked();
    popup = w;
    ready = new Promise((resolve) => {
      markReady = resolve;
    });
    win.addEventListener("message", onMessage);
    timer = win.setInterval(() => {
      if (popup === w && w.closed) lost();
    }, pollMs);
  }

  function open() {
    if (popup && !popup.closed) return;
    if (popup) lost();
    openWindow();
  }

  // Posts request `id` to the current window once it said it is listening,
  // unless it was answered or the window changed meanwhile.
  function post(id) {
    const target = popup;
    ready.then(() => {
      const asked = pending.get(id);
      if (!asked || popup !== target) return;
      // Brings the wallet's window to the front, so the approval it shows
      // is not hidden behind the page.
      try {
        if (typeof target.focus === "function") target.focus();
        target.postMessage(asked.message, origin);
      } catch (err) {
        pending.delete(id);
        asked.reject(err);
      }
    });
  }

  // Posts one request once the wallet said it is listening, and waits for
  // its answer. A refusal keeps the wallet's code.
  async function ask(what, method, params) {
    open();
    const id = nextId++;
    const message = params === undefined ? { id, method } : { id, method, params };
    const answer = new Promise((resolve, reject) => pending.set(id, { resolve, reject, message }));
    post(id);
    try {
      return await answer;
    } catch (err) {
      if (err && err.code === USER_REJECTED) throw new WalletRejected(what);
      throw Object.assign(new Error(`the wallet refused ${what}: ${(err && err.message) || err}`), { code: err && err.code });
    }
  }

  return {
    ...POPUP_WALLET,

    async connect() {
      const account = await ask("the connection", "ghost_getAccount");
      if (!account || typeof account.address !== "string" || !/^0x[0-9a-fA-F]{40}$/.test(account.address)) {
        throw new Error("the wallet answered without a Specter account address");
      }
      address = account.address.toLowerCase();
      return { address };
    },

    async signTransaction(fields) {
      if (!address) throw new Error("connect the wallet first");
      const answer = await ask("the transaction", "ghost_signTransaction", snapTransaction(fields));
      try {
        for (const [hex, limit] of [[answer.sender, 20], [answer.txHash, 32], [answer.envelope, MAX_SIGNED_COMMIT_BYTES]]) {
          if (typeof hex !== "string" || hex.length > 2 * limit + (hex.startsWith("0x") ? 2 : 0)) {
            throw new Error("unexpected signed transaction size");
          }
        }
        const signed = { sender: fromHex(answer.sender, 20), txHash: fromHex(answer.txHash, 32), envelope: fromHex(answer.envelope) };
        if (signed.envelope.length === 0) throw new Error("an empty envelope");
        return signed;
      } catch {
        throw new Error("the wallet answered without a signed transaction");
      }
    },

    // A fresh receive address of the wallet (ghost_newReceiveAddress), as
    // { address } in lower case, or null when the wallet does not know the
    // request (method not found). Turned down in the wallet, it is a
    // WalletRejected.
    async newReceiveAddress() {
      if (!address) throw new Error("connect the wallet first");
      let answer;
      try {
        answer = await ask("the new address", "ghost_newReceiveAddress");
      } catch (err) {
        if (err && err.code === METHOD_NOT_FOUND) return null;
        throw err;
      }
      if (!answer || typeof answer.address !== "string" || !/^0x[0-9a-fA-F]{40}$/.test(answer.address)) {
        throw new Error("the wallet answered without a receive address");
      }
      return { address: answer.address.toLowerCase() };
    },

    // Brings the wallet's window to the front while a request waits on it;
    // call it from a click, as browsers focus or open a window only then.
    // A window the user closed before the page noticed is opened again and
    // every waiting request is asked again there. False when nothing waits.
    show() {
      if (pending.size === 0) return false;
      if (popup && !popup.closed) {
        if (typeof popup.focus === "function") popup.focus();
        return true;
      }
      win.clearInterval(timer);
      win.removeEventListener("message", onMessage);
      popup = null;
      try {
        openWindow();
      } catch (err) {
        lost();
        throw err;
      }
      for (const id of pending.keys()) post(id);
      return true;
    },

    // Forgets the account and closes the wallet's window; the wallet keeps
    // its key.
    disconnect() {
      address = null;
      const w = popup;
      if (w) {
        lost();
        w.close();
      }
    },
  };
}
