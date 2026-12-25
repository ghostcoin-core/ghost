// Select a publisher artifact, never a checkpoint served by the website.
// This step has a read-only workflow token. It sees no data from the nodes.
import { appendFile } from "node:fs/promises";
import { pathToFileURL } from "node:url";

const name = "verified-network-6777972";
export async function publisherRun(api, repository, repositoryId) {
  const { artifacts } = await api("artifacts?name=" + name + "&per_page=50");
  const same = (id) => String(id) === repositoryId;
  const candidates = artifacts.filter((a) => a.name === name && !a.expired &&
    same(a.workflow_run?.repository_id) && same(a.workflow_run?.head_repository_id) &&
    a.workflow_run?.head_branch === "main").sort((a, b) => b.id - a.id);
  for (const artifact of candidates.slice(0, 5)) {
    const id = artifact.workflow_run.id;
    if (!Number.isSafeInteger(id) || id <= 0) throw new Error("invalid artifact source");
    const run = await api("runs/" + id);
    if (run.id === id && run.head_sha === artifact.workflow_run.head_sha &&
        run.repository?.full_name === repository && run.head_repository?.full_name === repository &&
        run.path === ".github/workflows/deploy-webapp.yml" && run.head_branch === "main" &&
        ["push", "schedule"].includes(run.event) && run.conclusion === "success") {
      if (artifact.size_in_bytes > 16384) throw new Error("invalid checkpoint size");
      return id;
    }
  }
  return null;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const { GITHUB_REPOSITORY, GITHUB_REPOSITORY_ID, GH_TOKEN, GITHUB_OUTPUT } = process.env;
  const api = async (path) => {
    const response = await fetch("https://api.github.com/repos/" + GITHUB_REPOSITORY + "/actions/" + path, {
      headers: { Authorization: "Bearer " + GH_TOKEN, Accept: "application/vnd.github+json" },
      redirect: "error",
      signal: AbortSignal.timeout(30000),
    });
    if (!response.ok) throw new Error("could not read prior publisher (HTTP " + response.status + ")");
    return response.json();
  };
  const run = await publisherRun(api, GITHUB_REPOSITORY, GITHUB_REPOSITORY_ID);
  await appendFile(GITHUB_OUTPUT, "run=" + (run ?? "") + "\n");
}
