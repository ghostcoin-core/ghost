export const CHAIN_ID = 6_777_972;

// Serve recorded headers, optionally with empty receipts for known blocks.
export function fixtureEndpoint(blocks, { calls, receipts = false } = {}) {
  const answer = (method, params) => {
    calls?.push(method);
    if (method === "eth_chainId") return { result: `0x${CHAIN_ID.toString(16)}` };
    if (method === "eth_blockNumber") return { result: blocks.at(-1).number };
    if (method === "eth_getBlockByNumber") {
      const n = params[0] === "latest" ? blocks.length - 1 : Number(BigInt(params[0]));
      return { result: blocks[n] ?? null };
    }
    if (receipts && method === "eth_getBlockReceipts") return { result: blocks.some((b) => b.hash === params[0]) ? [] : null };
    return { error: { code: -32601, message: `the stand-in serves no ${method}` } };
  };
  return async (_url, { body }) => {
    const { id, method, params } = JSON.parse(body);
    return new Response(JSON.stringify({ jsonrpc: "2.0", id, ...answer(method, params) }), { headers: { "content-type": "application/json" } });
  };
}
