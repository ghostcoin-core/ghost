// Independent stand-in state trie for EIP-1186. Keys are hashed here.
// A proof contains only the root and the hashed children along its path.
import { concat, fromHex, toHex, word } from "../../src/bytes.mjs";
import { rlpList, rlpString } from "../../src/header.mjs";

const empty = new Uint8Array(0);
const zero = rlpString(empty);
function compact(path, leaf) {
  const type = leaf ? 2 : 0;
  return rlpString(fromHex((path.length % 2 ? String(type + 1) : type + "0") + path));
}

export function trie(hash, pairs) {
  const key = (bytes) => toHex(hash(bytes)).slice(2);
  function build(items, depth) {
    if (!items.length) return null;
    const one = items[0];
    if (items.length === 1) {
      return { raw: rlpList([compact(one.path.slice(depth), true), rlpString(one.value)]) };
    }
    let i = depth;
    while (items.every((item) => item.path[i] === one.path[i])) i += 1;
    const ref = (node) => !node ? zero : node.raw.length < 32 ? node.raw : rlpString(hash(node.raw));
    if (i > depth) {
      const next = build(items, i);
      return { raw: rlpList([compact(one.path.slice(depth, i), false), ref(next)]),
        follow: (path) => path.startsWith(one.path.slice(0, i)) ? next : null };
    }
    const children = Array.from({ length: 16 }, (_, n) =>
      build(items.filter((item) => item.path[depth] === n.toString(16)), depth + 1));
    return { raw: rlpList([...children.map(ref), zero]), follow: (path) => children[parseInt(path[depth], 16)] };
  }
  const root = build(pairs.map(([bytes, value]) => ({ path: key(bytes), value })), 0);
  return {
    hash: hash(root?.raw ?? zero),
    proof(bytes) {
      const path = key(bytes);
      const nodes = [];
      for (let node = root; node; node = node.follow?.(path)) {
        if (node === root || node.raw.length >= 32) nodes.push(toHex(node.raw));
      }
      return nodes;
    },
  };
}

// Replay the 32-level right edge for an independent check of the
// verifier. Count is the big-endian integer at slot 1, the edge at 4..35.
export function stateOf(ghost, address, leaves) {
  const hash = (bytes) => ghost.keccak256(bytes);
  const tag = new TextEncoder().encode("ghost/coin-tree-node/v1");
  const slots = new Map();
  if (leaves.length) slots.set(1, word(leaves.length));
  for (const [position, { commitment }] of leaves.entries()) {
    let node = commitment;
    let level = 0;
    while ((position >>> level) & 1) {
      node = hash(concat([Uint8Array.of(tag.length), tag, Uint8Array.of(level), slots.get(4 + level), node]));
      level += 1;
    }
    slots.set(4 + level, node);
  }
  const storage = trie(hash, [...slots].map(([i, bytes]) =>
    [word(i), rlpString(bytes.slice(bytes.findIndex((b) => b !== 0)))]));
  const account = rlpList([Uint8Array.of(1), zero, rlpString(storage.hash), rlpString(hash(empty))]);
  const state = trie(hash, leaves.length ? [[fromHex(address), account]] : []);
  return {
    root: toHex(state.hash),
    proof: {
      address,
      accountProof: state.proof(fromHex(address)),
      storageProof: Array.from({ length: 36 }, (_, i) => ({
        key: toHex(word(i)), proof: storage.proof(word(i)), value: toHex(slots.get(i) ?? word(0)),
      })),
    },
  };
}
