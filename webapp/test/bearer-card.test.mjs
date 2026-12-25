import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

const source = readFileSync(new URL("../src/bearer-card.mjs", import.meta.url), "utf8");

test("the card displays one wei without truncating the amount to zero", () => {
  const value = "0.000000000000000001";
  const fields = { "panel-vanish": {}, "vanish-amount": { value } };
  const document = { getElementById: (id) => fields[id] };
  const current = new Function("document", source + "\nreturn current;")(document);
  assert.equal(current().amount, value);
});
