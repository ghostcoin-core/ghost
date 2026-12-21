// The build never runs here. Reproduce the manifest from a closed set of
// regular files, including the routes, before giving a publisher access.
import { createHash } from "node:crypto";
import { lstatSync, readFileSync, readdirSync } from "node:fs";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { hostedConfig } from "../../webapp/scripts/hosted-policy.mjs";
import { checkpointKeys, NETWORKS, withServedPin } from "../../webapp/src/header.mjs";
import { PUBLIC_CHAIN_ID } from "../../webapp/src/rpc.mjs";

const hash = (data) => createHash("sha256").update(data).digest("hex");
const json = (obj) => JSON.stringify(obj, null, 2) + "\n";
const hex = /^[0-9a-f]{64}$/;
const names = { wallet: "RELEASE.json", webapp: "SHA256SUMS" };

function requireCheck(condition, message) {
  if (!condition) throw new Error(message);
}

function configFor(site) {
  if (site === "webapp") return hostedConfig();
  const headers = JSON.parse(readFileSync(new URL("../../wallet/headers.json", import.meta.url), "utf8"));
  return { version: 3, routes: [{ src: "/(.*)", headers, continue: true }, { handle: "filesystem" }] };
}

function checkPin(bytes) {
  requireCheck(bytes && bytes.length <= 16384, "missing or oversized verified checkpoint");
  const pin = JSON.parse(bytes);
  const id = String(PUBLIC_CHAIN_ID);
  const accepted = withServedPin(NETWORKS, pin)[id]?.pin;
  requireCheck(accepted && pin.chainId === id && pin.totalWork.length <= 78 &&
    accepted.keyBlocks.length === checkpointKeys(accepted.height).length &&
    bytes.equals(Buffer.from(JSON.stringify({ chainId: id, ...accepted }) + "\n")),
    "unexpected checkpoint layout");
}

// Hash the actual bytes. Neither a manifest path nor a list of expected
// file names is ever used as an instruction to read an arbitrary file.
export function inspect(site, directory) {
  requireCheck(Object.hasOwn(names, site), "unknown site");
  const manifest = names[site];
  const files = new Map();
  let size = 0;
  const aliases = new Set();
  function visit(parent, depth) {
    const root = join(directory, parent);
    requireCheck(depth <= 5 && lstatSync(root).isDirectory(), "expected an ordinary directory");
    const children = readdirSync(root);
    requireCheck(children.length > 0, "unexpected empty directory");
    for (const child of children) {
      const path = parent ? parent + "/" + child : child;
      const file = join(directory, path);
      const stat = lstatSync(file);
      requireCheck(/^[A-Za-z0-9_][A-Za-z0-9_.-]*$/.test(child) && !child.includes("..") &&
        !child.endsWith(".") && !aliases.has(path.toLowerCase()), "unsafe or ambiguous site entry");
      aliases.add(path.toLowerCase());
      requireCheck(aliases.size <= 256 && path.length <= 240, "site inventory limit exceeded");
      if (stat.isDirectory()) {
        requireCheck(path === "static" || path.startsWith("static/"), "unexpected directory outside static");
        visit(path, depth + 1);
        continue;
      }
      requireCheck(stat.isFile() && stat.nlink === 1 && (path === "config.json" || path.startsWith("static/")),
        "expected a regular static file");
      size += stat.size;
      requireCheck(size <= 32 * 1024 * 1024 && stat.size > 0, "unexpected site size");
      files.set(path, readFileSync(file));
    }
  }
  visit("", 0);
  const config = files.get("config.json");
  requireCheck(config?.equals(Buffer.from(json(configFor(site)))), "hosting configuration differs from source");
  files.delete("config.json");
  const content = files.get("static/" + manifest);
  files.delete("static/" + manifest);
  requireCheck(files.has("static/index.html") && content, "missing entry page or manifest");
  const rows = [...files.keys()].sort().map(key => [key.slice(7), hash(files.get(key))]);
  const expected = site === "wallet" ? json({ files: Object.fromEntries(rows) })
    : rows.map(([name, digest]) => digest + "  " + name + "\n").join("");
  requireCheck(content.equals(Buffer.from(expected)), "manifest differs from the exact static tree");
  if (site === "webapp") checkPin(files.get("static/pin.json"));
  const configHash = hash(config);
  // Only the public checkpoint rotates on a schedule. It is checked in
  // the build, copied byte for byte and covered by every run's attestation.
  const fixed = rows.filter(([name]) => site !== "webapp" || name !== "pin.json");
  const publisher = ["package.json", "package-lock.json", "check-site.mjs", "check-live.mjs",
    "../workflows/deploy-" + site + ".yml", "../../webapp/scripts/hosted-policy.mjs",
    "../../webapp/src/bytes.mjs", "../../webapp/src/header.mjs", "../../webapp/src/rpc.mjs"].map(name =>
    hash(readFileSync(new URL(name, import.meta.url))));
  const policy = hash(JSON.stringify(["static-v1", site, configHash, fixed, publisher]));
  return { site, manifest, policy, subjects: { [manifest]: hash(content), "config.json": configHash } };
}

export function checkPolicy(candidate, enrolled) {
  requireCheck(typeof enrolled === "string" && hex.test(enrolled) && candidate.policy === enrolled,
    "site files, headers or publishing dependencies do not match the environment pin");
}

// Accept only the statement returned by a successful gh attestation verify.
// Its certificate, signature, runner, source and workflow are verified there.
export function checkRun(candidate, verified, env) {
  const { GITHUB_REPOSITORY: repo, GITHUB_REF: ref, GITHUB_SHA: sha,
    GITHUB_RUN_ID: run, GITHUB_RUN_ATTEMPT: attempt } = env;
  requireCheck(repo === "ghostcoin-core/ghost" && ref === "refs/heads/main" && /^[0-9a-f]{40}$/.test(sha) &&
    /^[1-9][0-9]*$/.test(run) && /^[1-9][0-9]*$/.test(attempt), "invalid publication context");
  const origin = "https://github.com/" + repo;
  const path = ".github/workflows/deploy-" + candidate.site + ".yml";
  const invocation = origin + "/actions/runs/" + run + "/attempts/" + attempt;
  const statement = verified?.[0]?.verificationResult?.statement;
  const job = statement?.predicate?.buildDefinition;
  const workflow = job?.externalParameters?.workflow;
  const runDetails = statement?.predicate?.runDetails;
  const source = job?.internalParameters?.github;
  requireCheck(Array.isArray(verified) && verified.length === 1 &&
    statement?._type === "https://in-toto.io/Statement/v1" &&
    statement?.predicateType === "https://slsa.dev/provenance/v1" &&
    job?.buildType === "https://actions.github.io/buildtypes/workflow/v1" &&
    source?.runner_environment === "github-hosted" &&
    source.repository_id === env.GITHUB_REPOSITORY_ID && source.repository_owner_id === env.GITHUB_REPOSITORY_OWNER_ID &&
    /^[1-9][0-9]*$/.test(source.repository_id) && /^[1-9][0-9]*$/.test(source.repository_owner_id) &&
    source.event_name === env.GITHUB_EVENT_NAME && ["push", "schedule", "workflow_dispatch"].includes(source.event_name) &&
    workflow?.repository === origin && workflow.ref === ref && workflow.path === path &&
    runDetails?.builder?.id === origin + "/" + path + "@" + ref &&
    runDetails?.metadata?.invocationId === invocation &&
    job.resolvedDependencies?.some(dep => dep.uri === "git+" + origin + "@" + ref && dep.digest?.gitCommit === sha),
    "attestation does not identify this workflow run and revision");
  const subjects = statement.subject;
  requireCheck(Array.isArray(subjects) && subjects.length === 2 &&
    Object.entries(candidate.subjects).every(([name, sha256]) =>
      subjects.some(entry => entry.name === name && entry.digest?.sha256 === sha256)),
    "attestation must cover both the manifest and the serving configuration");
}

function handoff(candidate, env) {
  const { GITHUB_RUN_ID: run, GITHUB_RUN_ATTEMPT: attempt } = env;
  requireCheck(/^[1-9][0-9]*$/.test(run) && /^[1-9][0-9]*$/.test(attempt), "invalid deployment attempt");
  return [run, attempt, candidate.subjects[candidate.manifest], candidate.subjects["config.json"]].join(".");
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [, , action, site, path, report] = process.argv;
  const candidate = inspect(site, resolve(path));
  if (action === "verified" && process.argv.length === 6) {
    checkRun(candidate, JSON.parse(readFileSync(report, "utf8")), process.env);
    candidate.handoff = handoff(candidate, process.env);
  } else if (action === "publish" && process.argv.length === 5) {
    checkPolicy(candidate, process.env.STATIC_SITE_SHA256);
    const actual = handoff(candidate, process.env);
    requireCheck(actual === process.env.VERIFIED_FILES, "deployment attempt or site changed since verification");
  } else {
    requireCheck(action === "inspect" && process.argv.length === 5, "expected inspect, verified or publish");
  }
  console.log(JSON.stringify(candidate));
}
