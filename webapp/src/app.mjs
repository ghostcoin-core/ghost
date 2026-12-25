// The page: renders the flow controller's state and forwards the user's
// input to it. All logic is in flow.mjs; nothing here keeps a key beyond
// the element that shows it, which is emptied when the step ends.

import { formatGhost, parseAddress, parseGhost } from "./chain.mjs";
import { DEFAULT_COMMIT_ENTRY, MAX_COMMIT_FEE, WALLET_APPROVAL, createFlow, normalKey, wrongWords } from "./flow.mjs";
// header.mjs, which build.sh ships, holds header-store.mjs's code.
import { createHeaderStore } from "./header.mjs";
import { INSTALL_LINES, INSTALL_SITE, probeLocalNode, systemOf } from "./local-node.mjs";
import { browserProver } from "./prover.mjs";
import { popupConnector } from "./popup-wallet.mjs";
import { DEFAULT_ENDPOINT, PUBLIC_ENDPOINTS, validateEndpoint } from "./rpc.mjs";

const $ = (id) => document.getElementById(id);

// Every block the app counts is one this page checked itself: its hash, its
// difficulty and its proof-of-work seal, on the chain with the most work
// from the start this build pins.
const SEAL_TRUST =
  "The page checks the block and its proof of work. A fork can undo it. The two public nodes share an operator. This app cannot verify settlement.";

// The internal done stage records a checked inclusion at a particular time.
const IN_A_BLOCK =
  "Pending a checked block. A fork can undo an inclusion. Blocks add no privacy. Check again before sending anything else.";

// The node the page found for itself while no endpoint is typed: null until
// the look ends, then "local" (a Ghost node on this computer), "public" (a
// public test node) or "none" (neither answered). See findNode.
let node = null;
// Whether an endpoint was typed under Network: it is used as typed and the
// look never replaces it.
let typed = false;

// The headers this page checked are kept in its own IndexedDB (public
// header fields only), so a later visit checks only the seals above them.
// The header chain starts from the newest pin: the one the deploy serves as
// pin.json beside the page when it is newer than this build's (loadNetworks).
const flow = createFlow({
  prover: browserProver(),
  endpoint: DEFAULT_ENDPOINT,
  commitEntry: DEFAULT_COMMIT_ENTRY,
  servedPin: true,
  headerStore: createHeaderStore(),
  onChange: render,
});

$("endpoint").value = flow.state.endpoint;
$("commit-entry").value = flow.state.commitEntry;

// The Vanish card's own state, beside the flow's: whether the commit is being
// sent (from the moment the three words match until the flow's check call
// returns), whether the key is shown again from the check screen, and the
// card's one plain error line. "vanish" or "summon" in `errorOwner` keeps the
// flow's raw error text out of the page while that card's line speaks for it.
let vanishSending = false;
let vanishShowAgain = false;
let vanishError = null;
let errorOwner = null;

const WRONG_WORDS = "Those words don't match your key. Check what you saved and try again.";
const REJECTED = "You rejected it in your wallet. Nothing was sent.";
// The card's line when a sent commit's wait for its block, or a step of it,
// gave up before the commit could be shown Done: the commit may be in the
// chain all the same, and Check again asks once more.
const MAYBE_IN_CHAIN = "Your coin may already be in the chain. Check again in a few minutes.";

// Whether a Vanish failed because the user turned the commit down in the
// wallet: the flow's WalletRejected, or the wallet's own code 4001.
function rejectedInWallet(err) {
  return Boolean(err) && (err.name === "WalletRejected" || err.code === 4001);
}

// A Vanish below the smallest the page sends (flow.minVanish): `min` wei.
class VanishTooSmall extends Error {
  constructor(min) {
    super("the amount is below the smallest Vanish");
    this.name = "VanishTooSmall";
    this.min = min;
  }
}

// `wei` rounded up to 4 decimals of SPECTER, as text.
function ghostUp(wei) {
  const unit = 10n ** 14n;
  return formatGhost(((wei + unit - 1n) / unit) * unit);
}

// The card's error line for a Vanish step that failed: a fixed sentence
// chosen by what failed, never the exception's own text.
function vanishErrorText(err, step) {
  if (err instanceof VanishTooSmall) {
    return `Vanish at least ${ghostUp(err.min)} SPECTER: a smaller coin could not pay the Summon fee later.`;
  }
  const v = flow.state.vanish;
  if ((step === "send" || step === "recheck") && v?.stage === "sent") return MAYBE_IN_CHAIN;
  if (step === "send" && v?.stage === "done") return "The last check found the commit in a block. The wallet balance could not be updated.";
  const said = String((err && err.message) || "");
  if (/^enter an amount|largest amount a coin can hold/.test(said)) return "Enter an amount of SPECTER, for example 1.5.";
  if (/less than the amount/.test(said)) return "Your balance is too low for this amount and the network fee.";
  if (/the app signs/.test(said)) return "The network's fee is higher than the app pays right now. Try again later.";
  if (/^connect a wallet/.test(said)) return "Connect your wallet first.";
  if (rejectedInWallet(err)) return REJECTED;
  if (/^the wallet could not sign/.test(said)) return "Your wallet could not sign the Vanish. Nothing was sent.";
  if (/^the wallet was disconnected/.test(said)) return "The wallet was disconnected. Nothing was sent.";
  if (/^The signed payment /.test(said)) return "The signed payment could not be verified. Nothing was sent.";
  if (/^The (connected account changed|commit was cancelled or changed)/.test(said)) {
    return "The payment changed during approval. Nothing was sent.";
  }
  if (/^The account nonce is out of range/.test(said)) return "The account could not be checked. Nothing was sent.";
  if (/^the (wallet answered|signed transaction|wallet's transaction hash)/.test(said)) {
    return "Your wallet's answer did not match the transaction. Nothing was sent.";
  }
  if (/^wait until/.test(said)) return "Wait until the current step is done.";
  if (step === "send" && v && v.stage === "dropped") {
    return "The chain dropped the commit. The key you saved still holds the coin if it comes back.";
  }
  const fixed = {
    start: "The key could not be made. Try again.",
    send: "The network refused the commit. Try again.",
    copy: "The key could not be copied. Write it down instead.",
    recheck: "The commit could not be checked. Try again.",
  };
  return fixed[step] || "Something went wrong. Try again.";
}

// Runs a Vanish step from a user action; a failure shows as the card's one
// plain error line.
function vanishAct(step, run) {
  return (event) => {
    if (event) event.preventDefault();
    errorOwner = "vanish";
    vanishError = null;
    render(flow.state);
    Promise.resolve()
      .then(run)
      .catch((err) => {
        vanishError = vanishErrorText(err, step);
        render(flow.state);
      });
  };
}

// The Summon card's own state, beside the flow's: whether the pasted key is
// being opened (and whether its error is to be shown: a paste or leaving
// the box, not typing), whether the reveal is being sent, the reveal record
// from before it (so the steps tick only for this one), the amount sent,
// the Done screen's figures and the card's one plain error line. The
// reveal is paid to the payout field's address. `summonConfirm` is the
// confirm screen's summon while it shows: the amount as typed, as
// formatted, the payout address it names, the connected wallet's address
// and the warnings it shows.
let summonOpening = false;
let queuedOpen = null; // Whether to show errors for the latest request, or null if none.
let summonConfirm = null;
let summonSending = false;
let summonBefore = null;
let summonPending = null;
let summonAmount = "";
let summonDone = null;
let summonRecheck = null;
let summonError = null;
let summonAmountError = null;

// The payout field: pre-filled, once per connected wallet and per Summon,
// with a fresh address of that wallet (flow.newReceiveAddress), or with the
// connected address when the wallet has none to give. `payoutFor` is the
// wallet address it was filled for, `payoutTyped` whether the user has
// typed in it since; a typed address is never replaced. Nothing is stored.
let payoutFor = null;
let payoutTyped = false;

// Fewer commits than this of a full Summon's `out + fee` among the receipts
// the page checked, and the amount warning shows.
const FEW_SAME_AMOUNT = 10;

const NO_PAYOUT = "Enter the address to pay, 0x and 40 hex digits.";
const ZERO_PAYOUT = "The zero address can't receive a Summon: the SPECTER would be lost.";
const SAME_ADDRESS =
  "This is your connected wallet's address, the one a Vanish is sent from. The chain shows that address on both sides, which links this Summon to its Vanish. A new address from your wallet avoids that.";
const VANISHED_ADDRESS =
  "This address sent a Vanish from this page. The chain shows it on both sides, which links this Summon to its Vanish. A new address from your wallet avoids that.";

const NOT_A_KEY = "That doesn't look like a Phantom Key. It should be 24 words.";
const NO_AMOUNT = "Enter an amount to summon.";
const SPENT = "This key's coin has already been summoned or moved. The key holds nothing now.";
const REFUSED = "The network's chain failed the app's own check, so nothing from it is shown. Try another node under Network.";
const DROPPED = "The chain dropped the summon before a block kept it. Your key still holds the coin. Summon again.";
const WALLET_CHANGED = "Your wallet changed before you confirmed. Nothing was sent. Press Summon again.";
const SUMMON_STEPS = ["summon-step-proof", "summon-step-send", "summon-step-confirm"];

// "This key holds <value> SPECTER.", and, when the amount fits the key but not
// beside the network fee, the most that can go out.
function holdsText(s, out) {
  const holds = `This key holds ${formatGhost(s.current.amount)} SPECTER.`;
  if (out === undefined || out > s.current.amount) return holds;
  return `${holds} After the network fee, at most ${formatGhost(s.available)} SPECTER can be summoned.`;
}

// The card's error line for a Summon step that failed: a fixed sentence
// chosen by what failed, never the exception's own text. A key that does
// not pass its check is named by a word's position at most.
function summonErrorText(err, step) {
  const said = String((err && err.message) || "");
  if (/^wait until/.test(said)) return "Wait until the current step is done.";
  const s = flow.state.summon;
  if (s && s.status === "refused") return REFUSED;
  if (step === "open") {
    if (s) return "The network could not be read. Check the node under Network and try again.";
    const word = /word (\d+) is not in the word list/.exec(said);
    if (word) return `Word ${word[1]} isn't a Phantom Key word. Check it against the key you saved.`;
    if (/do not pass the check/.test(said)) {
      return "This key doesn't pass its check. A word may be wrong or out of order: check it against the key you saved.";
    }
    if (/^not a valid Phantom Key: group \d+ does not match/.test(said)) {
      return "These digits don't pass their check. A digit may be wrong: check them against the key you saved.";
    }
    return NOT_A_KEY;
  }
  const r = s && s.lastReveal;
  if (r && r !== summonBefore && r.stage === "dropped") return DROPPED;
  if (r && r !== summonBefore && r.stage === "sent") {
    return "Payment pending. Check again before sending anything else.";
  }
  if (/^enter an amount/.test(said)) return NO_AMOUNT;
  if (s && s.current && /^the coin holds/.test(said)) return holdsText(s, 0n);
  if (/unspent|no coin to reveal/.test(said)) return SPENT;
  if (step === "recheck") return "The summon could not be checked. Try again.";
  return "The network didn't take the summon. Nothing left your key. Try again.";
}

// What the open key holds after a summon, or null when the chain was not
// read.
function restOf(s) {
  if (!s || (s.status !== "unclaimed" && s.status !== "claimed")) return null;
  return s.current ? s.current.amount : 0n;
}

// The step of the waiting screen, from the flow's own progress and the
// reveal record: 1 while the proof is made, 2 while it is sent, 3 while a
// block is waited for and checked.
function summonStepOf(state) {
  const p = state.progress ? state.progress.stage : "";
  if (state.progress?.checkingPayment || /waiting for a block|checking the block/.test(p)) return 3;
  if (/sending/.test(p)) return 2;
  const r = state.summon && state.summon.lastReveal;
  return r && r !== summonBefore && r.stage === "done" ? 3 : 1;
}

// A submission can be retried or still waiting for a block. Only the
// checked receipt moves this payment to the balance update.
function summonWaitingLine(state, step) {
  const p = state.progress?.stage ?? "";
  if (settling(state.progress)) return ""; // The settlement note is already visible.
  if (step === 3) {
    const r = state.summon?.lastReveal;
    if (r && r !== summonBefore && r.stage === "done") return "Payment included provisionally. Checking the remaining balance…";
    if (p === "waiting for a block") return "Sent. Waiting for a block…";
    if (/^(reading|checking) headers:/.test(p)) return sentCheckingLine(p);
    return "Sent. Checking the payment against the block…";
  }
  if (step === 2) return /again/.test(p) ? "Retrying the same payment…" : "Sending the payment…";
  if (p === "waiting for the next fee window") return "Waiting for the next network fee…";
  if (p === "waiting for the chain to move on") return "Waiting for the next block…";
  if (p === "proved") return "Proof ready. Checking the network fee…";
  if (p === "proving in the background worker") return "Making the proof on this device…";
  return "Checking the coin and network fee…";
}

// A line under the fields while the key is read or its coin must wait.
function summonNote(s) {
  if (summonOpening) return "Looking for your key's coin…";
  if (!s) return "";
  if (s.status === "not-found") return "No coin for this key yet. A Vanish shows here once a block holds it.";
  if (s.current && s.wait) return SETTLING_NOTE;
  return "";
}

// The one plain line while the coin's block is not yet 2 blocks deep, on
// the form and while a Summon waits for that block by itself.
const SETTLING_NOTE = "Your coin's block is not yet 2 blocks deep. Summon waits for it by itself, then goes on.";

// Whether the flow's progress is a Summon waiting for its coin's block
// (flow.mjs, settleWait).
function settling(p) {
  return Boolean(p && /blocks deep/.test(p.stage));
}

// The amount in the box, or null when it does not parse.
function amountOf(text) {
  try {
    return parseGhost(text);
  } catch {
    return null;
  }
}

// The same-address warning for the payout `text`: the connected wallet's
// address, or one this page sent a Vanish from. Empty otherwise, a
// half-typed address included. Advice only: it never blocks the Summon.
function payoutWarning(text, state) {
  const address = String(text).trim().toLowerCase();
  if (!address) return "";
  if (state.wallet && address === state.wallet.address) return SAME_ADDRESS;
  if ((state.vanishedFrom || []).includes(address)) return VANISHED_ADDRESS;
  return "";
}

// The amount warning for a Summon of `out`: only a full Summon, whose `out`
// plus the network fee is all the key holds, which is public and is what
// its Vanish committed, and only when fewer than FEW_SAME_AMOUNT commits in
// the receipts the page checked are of that amount (the flow's
// amountMatches). A partial Summon shows none. Advice only.
function amountWarning(s, out) {
  if (!s || !s.current || out === null || s.amountMatches == null) return "";
  if (out + s.fee !== s.current.amount || s.amountMatches >= FEW_SAME_AMOUNT) return "";
  const n = s.amountMatches;
  return (
    `A full Summon shows ${formatGhost(s.current.amount)} SPECTER with the network fee, and only ${n} ${n === 1 ? "Vanish" : "Vanishes"} ` +
    "the app checked are of that amount, so the amount alone can link this Summon to its Vanish. A partial Summon, less than Max, avoids that."
  );
}

// The remainder warning for a Summon of `out`: only a partial Summon whose
// remainder, what the key keeps after `out` and the network fee, is under
// the smallest coin the page would Vanish (the flow's smallestCoin, a few
// network fees). A full Summon leaves nothing and shows none. Advice only.
function remainderWarning(s, out) {
  if (!s || !s.current || out === null || s.fee == null || s.smallestCoin == null) return "";
  const rest = s.current.amount - out - s.fee;
  if (rest <= 0n || rest >= s.smallestCoin) return "";
  return "What stays in this key is too small to Summon again: its network fee could cost all of it. Summon a little less, or Max.";
}

// Fills the payout field for the connected wallet `w` with a fresh address
// of that wallet, or with its own address when it has none to give (the
// same-address warning then shows). The answer is dropped if the user typed
// meanwhile or the wallet changed.
async function fillPayout(w) {
  payoutFor = w.address;
  $("summon-payout").value = "";
  let fresh = null;
  try {
    fresh = await flow.newReceiveAddress();
  } catch {
    fresh = null;
  }
  if (payoutTyped || payoutFor !== w.address || flow.state.wallet !== w) return;
  $("summon-payout").value = fresh || w.address;
  render(flow.state);
}

// The Summon card: the paste box, the amount box and the payout field, the
// confirm screen, the waiting screen with its three steps while the reveal
// goes out, and Done.
function renderSummon(state) {
  const s = state.summon;
  // A replacement block can retire the last success while the page
  // is still checking the new evidence. Never show a stale Done card.
  const d = s?.lastReveal?.stage === "done" ? summonDone : null;
  const screen = summonSending ? "waiting" : d ? "done" : summonConfirm ? "confirm" : "form";
  $("summon-form").hidden = screen !== "form";
  $("summon-confirm").hidden = screen !== "confirm";
  $("summon-waiting").hidden = screen !== "waiting";
  $("summon-done").hidden = screen !== "done";

  const c = screen === "confirm" ? summonConfirm : null;
  $("summon-confirm-text").textContent = c ? `Summon ${c.amount} SPECTER to ${shortAddress(c.address)}` : "";
  $("summon-confirm").title = c ? c.address : "";
  $("summon-confirm-address").textContent = c ? c.address : "";
  $("summon-confirm-warning").textContent = c ? c.warnings.join(" ") : "";

  const pending = s?.lastReveal?.stage === "sent" || s?.claim?.stage === "sent";
  const coin = Boolean(s && !pending && s.status === "unclaimed" && s.current && s.current.amount > 0n && !summonOpening);
  $("summon-amount-area").hidden = !coin;
  // The payout field: a fresh address of the connected wallet once a coin
  // shows, empty with no wallet.
  const w = state.wallet;
  if (coin && w && !payoutTyped && payoutFor !== w.address) fillPayout(w);
  if (!w && !payoutTyped && payoutFor !== null) {
    payoutFor = null;
    $("summon-payout").value = "";
  }
  const onForm = coin && screen === "form";
  $("summon-payout-warning").textContent = onForm ? payoutWarning($("summon-payout").value, state) : "";
  const typed = onForm ? amountOf($("summon-amount").value) : null;
  $("summon-amount-warning").textContent = onForm ? [amountWarning(s, typed), remainderWarning(s, typed)].filter(Boolean).join(" ") : "";
  $("summon-in-key").textContent = coin ? `${formatGhost(s.current.amount)} SPECTER` : "—";
  $("summon-note").textContent = summonNote(s);
  $("summon-refresh").hidden = !pending;
  const connected = Boolean(state.wallet);
  $("summon-submit").textContent = pending ? "Payment pending" : !coin ? "Paste a key" : connected ? "Summon" : "Connect wallet";
  // A coin whose block is not yet 2 deep can still be summoned: the flow
  // waits for that block itself.
  $("summon-submit").disabled = !coin;

  const step = screen === "waiting" ? summonStepOf(state) : 0;
  $("summon-waiting-amount").textContent = screen === "waiting" ? summonAmount : "";
  $("summon-bar").dataset.step = String(Math.max(step, 1));
  SUMMON_STEPS.forEach((id, i) => {
    $(id).dataset.state = i + 1 < step ? "done" : i + 1 === step ? "now" : "";
  });
  const status = $("summon-waiting-step");
  const line = step ? summonWaitingLine(state, step) : "";
  if (status.textContent !== line) status.textContent = line;

  $("summon-inclusion").textContent = d ? `Last seen in block ${s.lastReveal.block}.` : "";
  $("summon-done-amount").textContent = d ? d.amount : "";
  $("summon-done-address").textContent = d ? shortAddress(d.address) : "";
  $("summon-done-address").title = d ? d.address : "";
  $("summon-done-rest").textContent =
    !d || d.rest === null
      ? ""
      : d.rest > 0n
        ? `${formatGhost(d.rest)} SPECTER is still in your key. The same key still works.`
        : "This key is now empty.";
  $("summon-recheck-status").textContent = d && summonRecheck ? summonRecheck : "";

  const spent = Boolean(s && !summonOpening && (s.status === "claimed" || (s.current && s.current.amount === 0n)));
  const refused = Boolean(s && s.status === "refused");
  $("summon-error").textContent = summonError || summonAmountError || (refused ? REFUSED : spent && screen === "form" ? SPENT : "");
}

// Runs a flow step from a user action; errors are shown from the state.
function act(step) {
  return (event) => {
    if (event) event.preventDefault();
    errorOwner = null;
    Promise.resolve()
      .then(step)
      .catch((err) => {
        $("error").textContent = err.message;
      });
  };
}

// The save check's inputs: one whole word for each position asked, of a
// key's 24 words.
function checkInputs(container, positions, wrong) {
  if (container.dataset.positions !== positions.join(",")) {
    container.replaceChildren(
      ...positions.map((p) => {
        const label = document.createElement("label");
        label.textContent = `Word ${p}`;
        const input = document.createElement("input");
        input.type = "text";
        input.inputMode = "text";
        input.autocomplete = "off";
        input.autocapitalize = "off";
        input.spellcheck = false;
        input.maxLength = 8;
        input.dataset.position = String(p);
        label.appendChild(input);
        return label;
      }),
    );
    container.dataset.positions = positions.join(",");
  }
  for (const input of container.querySelectorAll("input")) {
    input.setAttribute("aria-invalid", String(wrong.includes(Number(input.dataset.position))));
  }
}

function answers(container) {
  return [...container.querySelectorAll("input")].map((input) => input.value);
}

function clearCheck(container) {
  container.replaceChildren();
  delete container.dataset.positions;
}

// The key of Claim as it is shown: its words, or its digit view.
function shownKey(holder) {
  return holder.view === "digits" && holder.digits ? holder.digits : holder.key;
}

// The key panel and save check of Claim (`prefix`).
function renderKeyStep(prefix, holder) {
  const panel = $(`${prefix}-key`);
  const text = $(`${prefix}-key-text`);
  const form = $(`${prefix}-check`);
  const groups = $(`${prefix}-check-groups`);
  const showing = Boolean(holder && holder.key && (holder.stage === "shown" || holder.stage === "check"));
  panel.hidden = !showing;
  if (showing) {
    const shown = shownKey(holder);
    if (text.textContent !== shown) {
      text.textContent = shown;
      text.classList.add("blurred");
      $(`${prefix}-show`).textContent = "Show";
    }
    $(`${prefix}-digits`).textContent = holder.view === "digits" ? "Show as words" : "Show as digits";
  } else {
    text.textContent = "";
  }
  $(`${prefix}-saved`).disabled = !holder || holder.stage !== "shown";
  form.hidden = !holder || holder.stage !== "check";
  if (holder && holder.stage === "check") checkInputs(groups, holder.groups, holder.wrong);
  else clearCheck(groups);
}

// The flow's full Summon status and cover wording. The Summon card shows its
// own plain lines instead; these stay as the reference wording on cover and
// on a block holding a reveal, which the privacy wording test runs.
function describeSummon(s) {
  const lines = [];
  if (s.status === "scanning") return "Reading the chain…";
  if (s.status === "refused") return `No confirmations: ${s.refusal ?? "the endpoint's chain failed the proof-of-work check"}.`;
  if (s.status === "not-found") lines.push("No coin for this key yet. A commit shows once its block is in.");
  if (s.status === "claimed") lines.push("Claimed: a block of the chain holds the move or reveal of this key's coin.");
  if (s.status === "unclaimed" && s.current) {
    lines.push(`Unclaimed: ${formatGhost(s.current.amount)} SPECTER.`);
    lines.push(`Fee now: ${formatGhost(s.fee)} SPECTER; at most ${formatGhost(s.available)} SPECTER can go out.`);
  }
  const r = s.lastReveal;
  if (r && r.stage === "sent") {
    lines.push(`Sent: ${formatGhost(r.out)} SPECTER to ${r.recipient}, transaction ${r.txHash}. ${IN_A_BLOCK}`);
  }
  if (r && r.stage === "done") lines.push(`Provisional reveal of ${formatGhost(r.out)} SPECTER to ${r.recipient} in block ${r.block}.`);
  if (r && r.stage === "dropped") lines.push(`Reveal dropped: ${r.dropped}.`);
  lines.push(
    `Chain tip: block ${s.tip ?? "?"}. The coin tree's leaves and notes and the spent markers were checked against the block receipts of every block from the start this build pins.`,
  );
  lines.push(SEAL_TRUST);
  return lines.join(" ");
}

// How many coins the settled tree holds, or why the app waits. The count is
// of commitments, not people, and is information only: no advice to wait.
function describeCover(s) {
  if (s.status !== "unclaimed" || !s.current) return null;
  if (s.wait) return { warning: true, text: `Not yet: ${s.wait.message}.` };
  if (!s.cover) return null;
  const { height, covers, total } = s.cover;
  const more = total > covers ? ` ${total - covers} more are in newer blocks and will count once they are settled.` : "";
  return {
    warning: false,
    text:
      `The tree holds ${covers} coins as of block ${height}.${more} ` +
      "That is a count of commitments, not of people, and not a promise of anonymity: amounts and timing can still match your reveal to your commit.",
  };
}

// The wallet panel's own error line: a fixed sentence chosen by what failed,
// never the exception's own text.
let walletError = null;

const POPUP_BLOCKED =
  "The wallet window was blocked. If this page is open inside another app, open it in your browser (Safari, Chrome or Firefox), then try again.";

function walletErrorText(err, step) {
  const said = String((err && err.message) || "");
  if (/^wait until/.test(said)) return "Wait until the current step is done.";
  if (err && err.name === "PopupBlocked") return POPUP_BLOCKED;
  if (step === "refresh") return "The balance could not be read. Check the node under Network.";
  if (/rejected in your wallet/.test(said)) return "You rejected the connection in your wallet.";
  // Connected, but the balance could not be read.
  if (flow.state.wallet) return "The balance could not be read. Check the node under Network.";
  return "The wallet could not be connected. Try again.";
}

// Runs a wallet step from a user action; a failure shows as the panel's one
// plain error line.
function walletAct(step, run) {
  return (event) => {
    if (event) event.preventDefault();
    errorOwner = "wallet";
    walletError = null;
    render(flow.state);
    Promise.resolve()
      .then(run)
      .catch((err) => {
        walletError = walletErrorText(err, step);
        render(flow.state);
      });
  };
}

// The wallet: the list of wallets to connect while none is, or the
// connected account. Only quantum-safe wallets are listed.
function renderWallet(w) {
  const connected = Boolean(w);
  $("wallet-title").textContent = connected ? "Wallet" : "Connect a wallet";
  $("wallet-connect").hidden = connected;
  $("wallet-open").hidden = !connected;
  $("wallet-address").textContent = connected ? w.address : "";
  $("wallet-balance").textContent = connected && w.balance !== null ? formatGhost(w.balance) : "?";
  $("wallet-error").textContent = walletError || "";

  // The top-right button and the Vanish tab's balance line.
  $("wallet-button-text").textContent = connected ? shortAddress(w.address) : "Connect wallet";
  $("wallet-button").title = connected ? w.address : "";
  const known = connected && w.balance !== null;
  $("vanish-balance").textContent = known ? `${formatGhost(w.balance)} SPECTER` : "—";
  $("vanish-max").disabled = !known;
  $("vanish-submit").textContent = connected ? "Vanish SPECTER" : "Connect wallet";
}

// An address as the wallet button shows it: 0x3a…91c.
function shortAddress(address) {
  return `${address.slice(0, 4)}…${address.slice(-3)}`;
}

// The most a Vanish can commit: the balance less the most the commit's gas
// can cost.
function maxVanish(balance) {
  return balance > MAX_COMMIT_FEE ? balance - MAX_COMMIT_FEE : 0n;
}

// The 24 words in the numbered grid, put in with textContent only. The grid
// is filled while the key is shown or checked and emptied otherwise.
function renderWords(key) {
  const grid = $("vanish-words");
  if (!key) {
    grid.replaceChildren();
    return;
  }
  if (grid.childElementCount > 0) return;
  grid.replaceChildren(
    ...key.trim().split(/\s+/).map((word, i) => {
      const item = document.createElement("li");
      const number = document.createElement("span");
      number.className = "n";
      number.textContent = String(i + 1);
      const text = document.createElement("span");
      text.textContent = word;
      item.append(number, text);
      return item;
    }),
  );
}

// The Vanish card's line while the page checks the block that holds a sent
// commit. Far behind its pin, the page says how many headers it has read or
// checked, in fixed words, from the flow's stages (flow.mjs, headersStage
// and readingStage).
function sentCheckingLine(stage) {
  const count = (n) => Number(n).toLocaleString("en-US");
  const checking = /^checking headers: (\d+) of (\d+)$/.exec(stage);
  if (checking) return `Sent. Checking block headers: ${count(checking[1])} of ${count(checking[2])}…`;
  const reading = /^reading headers: (\d+)$/.exec(stage);
  if (reading) return `Sent. Reading block headers: ${count(reading[1])} so far…`;
  return "Sent. Checking the block that holds it…";
}

// The Vanish card: the amount box, then Save your Phantom Key, Check your
// key, the waiting bar while the commit is sent (asking for the wallet's
// approval first), and Done.
function renderVanish(v, approving, progress = null) {
  const holding = Boolean(v && v.key && (v.stage === "shown" || v.stage === "check"));
  renderWords(holding ? v.key : null);
  const screen = vanishSending
    ? "waiting"
    : !v
      ? "form"
      : v.stage === "shown" || (v.stage === "check" && vanishShowAgain)
        ? "key"
        : v.stage === "check"
          ? "check"
          : v.stage === "done"
            ? "done"
            : "after";
  $("vanish-form").hidden = screen !== "form";
  $("vanish-key").hidden = screen !== "key";
  $("vanish-check").hidden = screen !== "check";
  $("vanish-waiting").hidden = screen !== "waiting";
  $("vanish-done").hidden = screen !== "done";
  $("vanish-inclusion").textContent = screen === "done" ? `Last seen in block ${v.block}.` : "";
  $("vanish-after").hidden = screen !== "after";

  const amount = v ? formatGhost(v.amount) : "";
  for (const id of [
    "vanish-key-amount",
    "vanish-send-amount",
    "vanish-done-amount",
    "vanish-keystep-amount",
    "vanish-checkstep-amount",
    "vanish-waitstep-amount",
  ]) {
    $(id).textContent = amount;
  }
  if (v && v.stage === "check") checkInputs($("vanish-check-groups"), v.groups, v.wrong);
  else clearCheck($("vanish-check-groups"));
  const status = $("vanish-waiting-text");
  const line = screen === "waiting" ? vanishWaitingLine(v, approving, progress?.stage) : "";
  if (status.textContent !== line) status.textContent = line;

  const wrong = screen === "check" && v.wrong.length > 0;
  $("vanish-error").textContent = vanishError || (wrong ? WRONG_WORDS : "");
}

function vanishWaitingLine(v, approving, stage) {
  if (v?.stage === "done") return "Commit included provisionally. Checking your wallet balance…";
  if (approving) return "Approve the Vanish in the Specter wallet window. Can't see it? Show wallet.";
  if (stage === "checking the signed commit") return "Checking the signed commit…";
  if (stage === "sending the commit") return "Sending your commit…";
  if (v?.stage !== "sent") return "Preparing your commit…";
  if (!stage || /^waiting for (a )?block/.test(stage)) return "Sent. Waiting for a block to hold it…";
  return sentCheckingLine(stage);
}

// The Network panel's node lines, while no endpoint is typed: which node is
// in use once the look found one ("Your Specter node" or "Public test node"),
// the Run a node block once no Ghost node on this computer answered, neither
// before the look ends. The endpoint box follows the node in use unless it
// was edited.
const NODE_NAMES = { local: "Your Specter node", public: "Public test node" };
let shownEndpoint = null;

function renderNode(state) {
  const name = typed ? undefined : NODE_NAMES[node];
  $("node-in-use").hidden = !name;
  $("node-name").textContent = name ?? "";
  $("public-node-note").hidden = typed || node !== "public";
  $("local-node-run").hidden = typed || (node !== "public" && node !== "none");
  if (shownEndpoint !== null && !typed && $("endpoint").value === shownEndpoint) $("endpoint").value = state.endpoint;
  shownEndpoint = state.endpoint;
}

function render(state) {
  renderWallet(state.wallet);

  const v = state.vanish;
  renderVanish(v, Boolean(state.progress && state.progress.stage === WALLET_APPROVAL), state.progress);
  const vanishStatus = {
    sent: () => `Sent: a commit of ${formatGhost(v.amount)} SPECTER, transaction ${v.txHash}. ${IN_A_BLOCK}`,
    done: () =>
      `Provisional commit of ${formatGhost(v.amount)} SPECTER in block ${v.block}. Keep your key safe. ${SEAL_TRUST}`,
    dropped: () =>
      `Commit dropped: ${v.dropped}. Start Vanish again. The key you saved still holds the coin if the commit comes back.`,
  };
  $("vanish-status").textContent = v && vanishStatus[v.stage] ? vanishStatus[v.stage]() : "";
  $("vanish-recheck").hidden = !v || (v.stage !== "done" && v.stage !== "dropped" && v.stage !== "sent");
  $("vanish-recheck").textContent = v && v.stage === "sent" ? "Check again" : "Check the commit is still in the chain";

  renderSummon(state);
  const s = state.summon;
  if (s) {
    $("claim").hidden = !s.current && !(s.claim && (s.claim.stage === "done" || s.claim.stage === "dropped"));
    renderKeyStep("claim", s.claim);
    const c = s.claim;
    const claimStatus = {
      sent: () => `Sent: a claim of ${formatGhost(c.amount)} SPECTER to the new key, transaction ${c.txHash}. ${IN_A_BLOCK}`,
      done: () => `Provisional claim of ${formatGhost(c.amount)} SPECTER to the new key in block ${c.block}. ${SEAL_TRUST}`,
      dropped: () => `Claim dropped: ${c.dropped}. Press Refresh, then Claim again.`,
    };
    $("claim-status").textContent = c && claimStatus[c.stage] ? claimStatus[c.stage]() : "";
    $("claim-start").disabled = Boolean(s.lastReveal?.stage === "sent" ||
      (c && c.stage !== "done" && c.stage !== "dropped") || s.wait);
  }

  renderNode(state);
  $("chain-status").textContent = state.chainRefused ? `No confirmations: ${state.chainRefused}.` : "";
  $("network-button").classList.toggle("attention", Boolean(state.chainRefused));

  const p = state.progress;
  // A Vanish or Summon step speaks in the card: its waiting screen and its
  // error line.
  const cardOwns = errorOwner === "vanish" || errorOwner === "summon" || errorOwner === "wallet";
  // While a Summon waits for its coin's block, the one plain line says so.
  $("progress").textContent =
    summonSending && settling(p)
      ? SETTLING_NOTE
      : vanishSending || summonOpening || summonSending
        ? ""
        : p
          ? `${p.stage}… ${Math.round((Date.now() - p.since) / 1000)} s`
          : state.busy
            ? `${state.busy}…`
            : "";
  $("error").textContent = cardOwns ? "" : state.error || "";
  // While the wallet waits on an approval (connect, or a Vanish's commit).
  $("show-wallet").hidden = !state.walletAsking;
  for (const button of document.querySelectorAll("main button, #wallet-panel button, #network-panel button")) {
    if (!button.dataset.keepEnabled) button.toggleAttribute("aria-busy", Boolean(state.busy));
  }
}

// The elapsed time while a step runs.
setInterval(() => {
  if (flow.state.progress) render(flow.state);
}, 1000);

// A copied key stays on the clipboard for 60 seconds, then the page writes
// an empty text over it: clipboard stealers read or swap what is copied, and
// a Phantom Key there is the whole coin. There is no image of the key to
// save, because a phone puts a saved image in its photo library and cloud
// backup, where gallery-scanning malware reads it (docs/webapp.md).
const CLIPBOARD_CLEAR_MS = 60_000;
const COPIED = "Copied. The clipboard is cleared in 60 seconds: paste it now, and write the words down.";
let clipboardTimer = null;

// Copies `text` and says so in `note`; one clear for the latest copy. The
// note changes again only while it still says Copied.
async function copyKey(text, note) {
  await navigator.clipboard.writeText(text);
  note.textContent = COPIED;
  clearTimeout(clipboardTimer);
  clipboardTimer = setTimeout(() => {
    clipboardTimer = null;
    const say = (line) => {
      if (note.textContent === COPIED) note.textContent = line;
    };
    Promise.resolve()
      .then(() => navigator.clipboard.writeText(""))
      .then(
        () => say("The clipboard was cleared."),
        () => say("The clipboard could not be cleared. Copy something else over the key."),
      );
  }, CLIPBOARD_CLEAR_MS);
}

// `view(v)` shows the key as "words" or "digits". Copy takes the key as it
// is shown; it is a convenience beside writing it down.
function wireKeyButtons(prefix, holder, view) {
  $(`${prefix}-show`).addEventListener("click", () => {
    const text = $(`${prefix}-key-text`);
    const hidden = text.classList.toggle("blurred");
    $(`${prefix}-show`).textContent = hidden ? "Show" : "Hide";
  });
  $(`${prefix}-digits`).addEventListener(
    "click",
    act(() => {
      const h = holder();
      if (h && h.key) return view(h.view === "digits" ? "words" : "digits");
      return null;
    }),
  );
  $(`${prefix}-copy`).addEventListener(
    "click",
    act(async () => {
      const h = holder();
      if (h && h.key) await copyKey(shownKey(h), $(`${prefix}-copy-note`));
    }),
  );
}

$("network-form").addEventListener(
  "submit",
  act(() => {
    // An endpoint box left as the page filled it keeps the node the page
    // found (and the public nodes to move to); one edited is typed, used as
    // typed from then on.
    const text = $("endpoint").value;
    if (typed || text !== flow.state.endpoint) {
      if (document.documentElement?.hasAttribute?.("data-hosted-rpc")) {
        const allowed = [DEFAULT_ENDPOINT, ...PUBLIC_ENDPOINTS].map(validateEndpoint);
        if (!allowed.includes(validateEndpoint(text))) {
          throw new Error("This site can use the default local node or either built-in public node. Use a self-hosted copy for another endpoint.");
        }
      }
      flow.setEndpoint(text);
      typed = true;
    }
    flow.setCommitEntry($("commit-entry").value);
    $("endpoint").value = flow.state.endpoint;
    render(flow.state);
  }),
);
// The Ghost pop-up wallet, the only wallet: its window opens from this
// click, keeps the account key on the wallet's own origin and asks the user
// there.
$("wallet-option-popup").addEventListener(
  "click",
  walletAct("connect", () => flow.walletConnect(popupConnector())),
);
// Show wallet: focuses the wallet's window, or opens it again and asks again
// when it was closed. Called inside the click, the user gesture browsers
// need to focus or open a window. A blocked window says so in the panel.
$("show-wallet").addEventListener("click", (event) => {
  if (event) event.preventDefault();
  try {
    flow.walletShow();
  } catch (err) {
    errorOwner = "wallet";
    walletError = walletErrorText(err, "show");
    render(flow.state);
  }
});
$("wallet-refresh").addEventListener(
  "click",
  walletAct("refresh", () => flow.walletRefresh()),
);
$("wallet-disconnect").addEventListener(
  "click",
  walletAct("disconnect", () => flow.walletDisconnect()),
);

// The key leaves the page's memory: the flow drops the Vanish step and the
// grid is emptied. On Done, on leaving the Vanish tab and on pagehide; before
// the three words match, nothing has been sent.
function forgetVanish() {
  $("vanish-words").replaceChildren();
  $("vanish-copy-note").textContent = "";
  clearCheck($("vanish-check-groups"));
  vanishShowAgain = false;
  vanishError = null;
  flow.vanishCancel();
}

// The Vanish button opens the wallet list while no wallet is connected.
$("vanish-form").addEventListener(
  "submit",
  vanishAct("start", async () => {
    const w = flow.state.wallet;
    if (!w) return openPanel("wallet-panel");
    const text = $("vanish-amount").value;
    const amount = parseGhost(text);
    if (w.balance !== null && amount > maxVanish(w.balance)) {
      throw new Error("the wallet holds less than the amount and the most the gas can cost");
    }
    // A coin under a few Summon fees may never be summoned: the protocol
    // takes it, the page does not send it.
    const min = await flow.minVanish();
    if (amount > 0n && amount < min) throw new VanishTooSmall(min);
    vanishShowAgain = false;
    await flow.vanishStart(text);
    // The tab was left while the key was made: it goes at once.
    if ($("card").dataset.tab !== "vanish") forgetVanish();
    else flow.prepareVanishHeaders();
    return null;
  }),
);
$("vanish-max").addEventListener("click", () => {
  const w = flow.state.wallet;
  if (w && w.balance !== null) $("vanish-amount").value = formatGhost(maxVanish(w.balance));
});
// Copy takes the 24 words; it is a convenience beside writing them down.
$("vanish-copy").addEventListener(
  "click",
  vanishAct("copy", async () => {
    const v = flow.state.vanish;
    if (v && v.key) await copyKey(v.key, $("vanish-copy-note"));
  }),
);
$("vanish-saved").addEventListener(
  "click",
  vanishAct("saved", () => {
    if (vanishShowAgain) {
      vanishShowAgain = false;
      render(flow.state);
      return;
    }
    flow.vanishSaved();
  }),
);
$("vanish-back").addEventListener("click", () => {
  vanishShowAgain = true;
  vanishError = null;
  render(flow.state);
});
// The only place the commit is sent: the check form's submit. The waiting
// bar shows once the three words match, until the flow's check returns; a
// wrong word sends nothing and the card stays on the check. The connected
// wallet then asks the user to approve the commit: turned down there,
// nothing is sent, the new key is dropped and the card is back at the
// amount. Any other failure to sign sends nothing either and stays on the
// check, with its own line.
$("vanish-check").addEventListener(
  "submit",
  vanishAct("send", async () => {
    const v = flow.state.vanish;
    const given = answers($("vanish-check-groups"));
    vanishSending = Boolean(v && v.key && v.groups && wrongWords(v.key, v.groups, given).length === 0);
    render(flow.state);
    try {
      await flow.vanishCheck(given);
    } catch (err) {
      if (v?.stage === "check" && rejectedInWallet(err)) forgetVanish();
      throw err;
    } finally {
      vanishSending = false;
      render(flow.state);
    }
  }),
);
// Both screens can reread the original payment. Neither handler sends it.
const checkCommit = vanishAct("recheck", async () => {
  const v = await flow.vanishRecheck();
  if (v && v.stage === "sent") throw new Error("the commit is still shown Sent");
});
$("vanish-recheck").addEventListener("click", checkCommit);
$("vanish-inclusion-recheck").addEventListener("click", checkCommit);
for (const id of ["vanish-done-button", "vanish-after-done"]) {
  $(id).addEventListener("click", () => {
    forgetVanish();
    $("vanish-amount").value = "";
  });
}
window.addEventListener("pagehide", forgetVanish);

// The key leaves the page's memory: the paste box, the amount and the
// payout field are emptied and the flow closes the key. On Done, on leaving
// the Summon tab and on pagehide. The next Summon gets a fresh address.
function forgetSummon() {
  $("summon-key").value = "";
  $("summon-amount").value = "";
  $("summon-payout").value = "";
  payoutFor = null;
  payoutTyped = false;
  summonConfirm = null;
  summonDone = null;
  summonPending = null;
  summonRecheck = null;
  summonError = null;
  summonAmountError = null;
  queuedOpen = null;
  flow.summonClose();
}

// A pasted key is checked once it holds 24 words, or the 48, 84 or 96
// digits of the digit form's groups.
function keyComplete(text) {
  const parts = String(text).split(/[\s-]+/).filter(Boolean);
  if (parts.length === 24 && parts.every((p) => /^[a-z]+$/i.test(p))) return true;
  const digits = parts.join("");
  return parts.length > 0 && /^\d+$/.test(digits) && [48, 84, 96].includes(digits.length);
}

// Opens the pasted key: the worker checks it, then the flow scans for its
// coin. `loud` shows a refusal (a paste, or leaving the box); while typing
// none shows.
async function openKey(loud) {
  const text = $("summon-key").value;
  if (summonOpening) {
    queuedOpen ||= loud;
    return;
  }
  const changed = () => normalKey(text) !== normalKey($("summon-key").value);
  const s = flow.state.summon;
  if (!text.trim() || (s && s.key === normalKey(text))) return;
  if (s) flow.summonClose();
  errorOwner = "summon";
  summonError = null;
  summonOpening = true;
  render(flow.state);
  try {
    await flow.summonOpen(text);
  } catch (err) {
    if (!changed() && (loud || queuedOpen || flow.state.summon)) {
      summonError = summonErrorText(err, "open");
    }
    // A key whose chain could not be read is closed, to be opened again.
    if (flow.state.summon && flow.state.summon.status === "scanning") flow.summonClose();
  } finally {
    summonOpening = false;
  }
  const retry = queuedOpen;
  queuedOpen = null;
  const now = flow.state.summon;
  // The tab was left while the key opened: it goes at once. A key edited
  // meanwhile is closed, to be checked again.
  if ($("card").dataset.tab !== "summon") forgetSummon();
  else if (changed()) {
    if (now) flow.summonClose();
    if (retry !== null && $("summon-key").value.trim()) return openKey(retry);
  }
  render(flow.state);
}

$("summon-key").addEventListener("input", (event) => {
  queuedOpen = null;
  summonAmountError = null;
  summonError = null;
  const s = flow.state.summon;
  if (s && !summonOpening && s.key !== normalKey($("summon-key").value)) flow.summonClose();
  const pasted = Boolean(event && /^insertFrom(Paste|Drop)/.test(event.inputType || ""));
  if (keyComplete($("summon-key").value)) openKey(pasted);
  else render(flow.state);
});
$("summon-key").addEventListener("blur", () => openKey(true));

// The Done screen's figures for a reveal the flow shows Done.
function summonDoneOf(r) {
  return { amount: formatGhost(r.out), address: r.recipient, rest: restOf(flow.state.summon) };
}

// A checked payment and a fresh remaining balance are separate results.
// If the scan fails, keep the receipt and leave the previous balance off.
function confirmedWithoutBalance(r) {
  summonDone = { ...summonDoneOf(r), rest: null };
  summonRecheck = "Payment included provisionally. The remaining balance could not be updated. Check again.";
  summonPending = null;
  summonError = null;
}

// Summon pays the payout field's address, by default a fresh address of the
// connected wallet; with no wallet connected the main button opens the
// wallet list. An amount that does not parse, or is more than the key can
// send, and a payout that is not an address are refused here, never
// rounded. The warnings are advice and never block. Pressing Summon proves
// and sends nothing: it opens the confirm screen, which names the amount
// and the payout address, with the same warnings.
$("summon-form").addEventListener("submit", (event) => {
  if (event) event.preventDefault();
  const s = flow.state.summon;
  if (!s || !s.current || summonOpening || summonSending || summonConfirm ||
      s.lastReveal?.stage === "sent" || s.claim?.stage === "sent") return;
  if (!flow.state.wallet) {
    openPanel("wallet-panel");
    return;
  }
  errorOwner = "summon";
  summonError = null;
  const text = $("summon-amount").value;
  let out = null;
  try {
    out = parseGhost(text);
  } catch {
    out = null;
  }
  summonAmountError = null;
  if (out === null || out === 0n) summonAmountError = NO_AMOUNT;
  else if (out > s.available) summonAmountError = holdsText(s, out);
  if (summonAmountError) return render(flow.state);
  let to = null;
  try {
    to = parseAddress($("summon-payout").value);
  } catch {
    summonError = NO_PAYOUT;
  }
  if (!summonError && /^0x0{40}$/.test(to)) summonError = ZERO_PAYOUT;
  if (!summonError) {
    summonConfirm = {
      amount: text.trim(),
      shown: formatGhost(out),
      address: to,
      wallet: flow.state.wallet.address,
      warnings: [payoutWarning(to, flow.state), amountWarning(s, out), remainderWarning(s, out)].filter(Boolean),
    };
  }
  render(flow.state);
});
function summonAmountChanged() {
  summonAmountError = null;
  render(flow.state);
}
$("summon-max").addEventListener("click", () => {
  const s = flow.state.summon;
  if (s && s.current) $("summon-amount").value = formatGhost(s.available);
  summonAmountChanged();
});
$("summon-amount").addEventListener("input", summonAmountChanged);
// A typed payout is the user's: it is never replaced by a fresh address.
$("summon-payout").addEventListener("input", () => {
  payoutTyped = true;
  summonAmountError = null;
  summonError = null;
  render(flow.state);
});

// Cancel on the confirm screen: back to the form, the key and the amount
// as they were; nothing is proved or sent.
$("summon-cancel").addEventListener("click", () => {
  if (summonSending) return;
  summonConfirm = null;
  render(flow.state);
});

// Confirm Summon: the only place a reveal is proved and sent, for the amount
// and the payout address the confirm screen named. A second press while it
// runs does nothing; a wallet changed since the screen opened sends nothing.
$("summon-confirm-button").addEventListener("click", async () => {
  const c = summonConfirm;
  if (!c || summonSending) return;
  summonConfirm = null;
  errorOwner = "summon";
  summonError = null;
  const s = flow.state.summon;
  if (!s || !s.current || s.lastReveal?.stage === "sent" || s.claim?.stage === "sent") {
    render(flow.state);
    return;
  }
  if (!flow.state.wallet || flow.state.wallet.address !== c.wallet) {
    summonError = WALLET_CHANGED;
    render(flow.state);
    return;
  }
  summonAmount = c.shown;
  summonBefore = s.lastReveal;
  summonSending = true;
  render(flow.state);
  try {
    const r = await flow.summonReveal({ amount: c.amount, recipient: c.address });
    summonDone = summonDoneOf(r);
    summonRecheck = null;
  } catch (err) {
    summonError = summonErrorText(err, "send");
    const r = flow.state.summon && flow.state.summon.lastReveal;
    summonPending = r && r !== summonBefore && r.stage === "sent" ? r : null;
    if (r && r !== summonBefore && r.stage === "done") confirmedWithoutBalance(r);
  } finally {
    summonSending = false;
    summonBefore = null;
  }
  if ($("card").dataset.tab !== "summon") forgetSummon();
  render(flow.state);
});

// Check again: the flow asks about a reveal shown Sent again, and reads the
// key's coin and the tree-state rule anew.
$("summon-refresh").addEventListener("click", async () => {
  errorOwner = "summon";
  summonError = null;
  try {
    await flow.summonRefresh();
    const r = flow.state.summon && flow.state.summon.lastReveal;
    if (summonPending && r === summonPending && r.stage === "done") summonDone = summonDoneOf(r);
    if (r && r === summonPending && r.stage === "dropped") summonError = DROPPED;
    if (!r || r.stage !== "sent") summonPending = null;
  } catch (err) {
    const r = flow.state.summon?.lastReveal;
    if (r && r === summonPending && r.stage === "done") confirmedWithoutBalance(r);
    else summonError = summonErrorText(err, "recheck");
  }
  render(flow.state);
});

// After Done, the reveal's block is asked about again: a reorganisation can
// have dropped it, and the key then holds the coin again.
$("summon-recheck").addEventListener("click", async () => {
  errorOwner = "summon";
  summonError = null;
  summonRecheck = null;
  render(flow.state);
  try {
    await flow.summonRefresh();
    const s = flow.state.summon;
    const r = s && s.lastReveal;
    if (r && r.stage === "dropped") {
      summonDone = null;
      summonError = DROPPED;
    } else if (r && r.stage === "sent") {
      summonError = "The previous block changed. The payment is unconfirmed. Check again before sending anything else.";
    } else if (r && r.stage === "done" && summonDone) {
      summonRecheck = `Checked again in block ${r.block}. A fork can still undo it.`;
      const rest = restOf(s);
      if (rest !== null) summonDone.rest = rest;
    }
  } catch (err) {
    const r = flow.state.summon?.lastReveal;
    if (r?.stage === "done" && summonDone) {
      summonDone.rest = null;
      summonRecheck = "The last check found the payment in a block. Its current status is unknown. Check again.";
    } else summonError = summonErrorText(err, "recheck");
  }
  const latest = flow.state.summon?.lastReveal;
  if (latest?.stage === "sent") {
    summonDone = null;
    summonPending = latest;
  }
  render(flow.state);
});
$("summon-done-button").addEventListener("click", () => {
  forgetSummon();
  render(flow.state);
});
window.addEventListener("pagehide", forgetSummon);
$("claim-start").addEventListener("click", act(() => flow.claimStart()));
wireKeyButtons(
  "claim",
  () => flow.state.summon && flow.state.summon.claim,
  (view) => flow.claimView(view),
);
$("claim-saved").addEventListener("click", act(() => flow.claimSaved()));
$("claim-check").addEventListener("submit", act(() => flow.claimCheck(answers($("claim-check-groups")))));

// The folder tabs: a click, or the arrow keys, Home and End on the tab list.
const TABS = ["vanish", "summon"];

function selectTab(name, focus) {
  // Leaving Vanish drops its key; nothing is sent unless the check passed.
  if ($("card").dataset.tab === "vanish" && name !== "vanish") forgetVanish();
  // Leaving Summon drops its key from the page and the flow.
  if ($("card").dataset.tab === "summon" && name !== "summon") forgetSummon();
  for (const t of TABS) {
    const on = t === name;
    const tab = $(`tab-${t}`);
    tab.setAttribute("aria-selected", String(on));
    tab.tabIndex = on ? 0 : -1;
    $(`panel-${t}`).hidden = !on;
  }
  $("card").dataset.tab = name;
  if (focus) $(`tab-${name}`).focus();
}

for (const t of TABS) $(`tab-${t}`).addEventListener("click", () => selectTab(t, false));
$("tab-vanish").parentElement.addEventListener("keydown", (event) => {
  const at = TABS.indexOf($("card").dataset.tab);
  const to = {
    ArrowLeft: (at + TABS.length - 1) % TABS.length,
    ArrowRight: (at + 1) % TABS.length,
    Home: 0,
    End: TABS.length - 1,
  }[event.key];
  if (to === undefined) return;
  event.preventDefault();
  selectTab(TABS[to], true);
});

// The wallet, Network and About panels: one open at a time, each toggled by
// its button and closed by Escape.
const PANELS = { "wallet-panel": "wallet-button", "network-panel": "network-button", "about-panel": "about-button" };

function openPanel(id) {
  for (const [panel, button] of Object.entries(PANELS)) {
    $(panel).hidden = panel !== id;
    $(button).setAttribute("aria-expanded", String(panel === id));
  }
}

function closePanels() {
  const open = Object.keys(PANELS).find((panel) => !$(panel).hidden);
  openPanel(null);
  if (open) $(PANELS[open]).focus();
}

for (const [panel, button] of Object.entries(PANELS)) {
  $(button).addEventListener("click", () => ($(panel).hidden ? openPanel(panel) : closePanels()));
}
for (const button of document.querySelectorAll("[data-close]")) button.addEventListener("click", closePanels);
document.addEventListener("keydown", (event) => {
  if (event.key === "Escape") closePanels();
});

// The Run a node block: a local verification command for the system, as fixed
// text with one Copy button, and the install site. Systems without a published
// installer (Windows) show a short note instead of a command or Copy button.
// Copying a public line needs no error: a refused clipboard leaves the line
// to be selected.
const INSTALL_SYSTEM = systemOf(navigator.userAgent);
const INSTALL_LINE = Object.hasOwn(INSTALL_LINES, INSTALL_SYSTEM) ? INSTALL_LINES[INSTALL_SYSTEM] : null;
$("local-node-site").href = INSTALL_SITE;
if (INSTALL_LINE != null) {
  $("local-node-system").textContent = INSTALL_SYSTEM;
  $("local-node-line").textContent = INSTALL_LINE;
  $("local-node-prompt").hidden = false;
  $("local-node-command").hidden = false;
  $("local-node-unavailable").hidden = true;
  $("local-node-copy").addEventListener("click", () => {
    Promise.resolve()
      .then(() => navigator.clipboard.writeText(INSTALL_LINE))
      .then(
        () => {
          $("local-node-copy").textContent = "Copied";
        },
        () => {},
      );
  });
} else {
  $("local-node-prompt").hidden = true;
  $("local-node-command").hidden = true;
  $("local-node-unavailable").hidden = false;
}

// One look for a node, on page load and only while no endpoint is typed:
// first a Ghost node on this computer, which is simply the default endpoint
// the flow already uses, so nothing is set or stored; when none answers, the
// public test nodes in order (flow.usePublicNode), each used only if it
// names the public test network within a short time. Whatever it finds
// stays for the page load; a typed endpoint is never replaced. A failed look
// is silent: no error line, no message, no second try.
function findNode() {
  if (typed) return;
  probeLocalNode(fetch, DEFAULT_ENDPOINT)
    .then(async (found) => {
      if (found) return "local";
      if (typed) return null;
      return (await flow.usePublicNode()) ? "public" : "none";
    })
    .then(
      (found) => {
        node = found;
        renderNode(flow.state);
      },
      () => {
        node = "none";
        renderNode(flow.state);
      },
    );
}

render(flow.state);
findNode();
