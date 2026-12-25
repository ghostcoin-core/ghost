import { readFileSync } from "node:fs";

export const html = readFileSync(new URL("../../index.html", import.meta.url), "utf8");
export const source = readFileSync(new URL("../../src/app.mjs", import.meta.url), "utf8");

const indexTags = (pattern) => new Map([...html.matchAll(pattern)].map((m) => [m[1], m[0]]));
export const tags = indexTags(/<[a-z]+\b[^>]*\bid="([^"]+)"[^>]*>/gi);
export const tagsWithDigits = indexTags(/<[a-z0-9]+\b[^>]*\bid="([^"]+)"[^>]*>/gi);

// A typed key as the flow controller's normalKey gives it to the module: any
// run of white space made one space.
export const normalKey = (text) => String(text).trim().split(/\s+/).join(" ");

export const FEE = 10n ** 14n;
export const WALLET = `0x3a${"0".repeat(34)}091c`;
// The fresh address the stand-in wallet hands out for the payout.
export const FRESH = `0x7c${"0".repeat(34)}044d`;
export const KEY = Array.from({ length: 24 }, (_, i) => `word${String.fromCharCode(97 + i)}`).join(" ");

export const settle = async (n = 4) => {
  for (let i = 0; i < n; i++) await new Promise((resolve) => setImmediate(resolve));
};
