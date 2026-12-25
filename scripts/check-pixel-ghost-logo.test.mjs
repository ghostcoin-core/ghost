import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { deflateSync } from "node:zlib";
import { expectedSize, glyphProblems, icoSizes, pngPixels, smallProblems } from "./check-pixel-ghost-logo.mjs";

test("neither logo accepts additional artwork", () => {
  for (const [name, check] of [["primary", glyphProblems], ["small", smallProblems]]) {
    const svg = readFileSync(new URL(`../design/brand-kit-v1/svg/ghost-logo-${name}.svg`, import.meta.url), "utf8");
    assert.deepEqual(check(svg, name), []);
    for (const shape of ['<circle r="5"/>', '<rect width="30" height="30"/>', '<polygon points="0,0 5,0 5,5"/>']) {
      assert.notDeepEqual(check(svg.replace("</svg>", shape + "</svg>"), name), [], name + shape);
    }
  }
});

test("PNG rows need a filter byte and exactly four bytes per RGBA pixel", () => {
  const header = Buffer.alloc(33);
  header.write("\x89PNG\r\n\x1a\n", "latin1");
  header.writeUInt32BE(13, 8);
  header.write("IHDR", 12);
  header.writeUInt32BE(1, 16);
  header.writeUInt32BE(1, 20);
  header.set([8, 6], 24);
  const decode = (length) => {
    const data = deflateSync(Buffer.alloc(length));
    const chunk = Buffer.alloc(12 + data.length);
    chunk.writeUInt32BE(data.length);
    chunk.write("IDAT", 4);
    chunk.set(data, 8);
    return pngPixels(Buffer.concat([header, chunk]));
  };
  assert.equal(decode(5).px.length, 4);
  for (const length of [4, 6]) assert.throws(() => decode(length), /scanline/);
});

test("ICO sizes require complete square entries", () => {
  const ico = Buffer.alloc(6 + 2 * 16);
  ico.writeUInt16LE(1, 2);
  ico.writeUInt16LE(2, 4);
  ico.set([16, 16], 6);
  assert.deepEqual(icoSizes(ico), [16, 256]);
  assert.equal(icoSizes(ico.subarray(0, -1)), null);
  ico[7] = 32;
  assert.equal(icoSizes(ico), null);
});

test("named and lockup PNGs accept either path separator", () => {
  for (const sep of ["/", "\\"]) {
    assert.deepEqual(expectedSize("favicon" + sep + "apple-touch-icon.png"), [180, 180]);
    assert.deepEqual(expectedSize("png" + sep + "ghost-lockup-512.png"), [512, null]);
  }
});
