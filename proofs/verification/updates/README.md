# Source verification and future numbered releases

## Source-only distribution

[SourceRecord.lean](SourceRecord.lean) models the build comparison in the
pinned node's source guide. The inputs are authenticated statements for
the chosen repository, workflow, main branch and full revision. A complete
record contains the source archive and four named binary digests. At least
one push record must match the archive. All matching records must agree on
each complete subject, including other platforms and extra metadata.
Repeated identical records give the same result.
The target comparison then admits only the recorded digest for the chosen
OS and architecture.

The extractor runs the pinned guide's two jq filters on synthetic data and
checks twenty-two record selections, four platform matches and four malformed
lists. The model assumes correct signature verification, event labels,
parsing and hashes. It cannot prove the identity of an independent operator,
the provenance of an initially chosen commit, the integrity of the build
host or the correctness of the resulting executable.

## Deferred installer policy

The remaining checks cover the proposed numbered installer for Linux and macOS.
These checks cannot enroll an authority, authorize a release or change a node.
The selected node source still has an unconfigured approval pair. Its
existing deployed versions may use different update policies.

## What the results say

[Installer.lean](Installer.lean) takes the higher of the approval record
and compatibility build number. It requires at least that number and
the running check's minimum. Equality with the recorded floor requires
the same approval record, including the installer digest. A machine with
only a legacy build number needs a strictly newer release for migration.
Automatic checks cannot enroll a missing authority.

[Choice.lean](Choice.lean) checks the operator's choice between changes
to the schedule. A daily schedule requires an exact opt-in without a
veto. A manual node presented only with release listings, timer events
and legacy calls keeps its records and runs no update. Every activation
requires a manual request or an enabled timer. Both use the already
enrolled authority. A first installation is a separate action.

The model assumes the service manager respects that choice and that the
caller reports the actual event. It cannot tell who ran an executable.
The projection executes the installer's flag and legacy handoff branches
in isolation and compares 49 flag pairs and two handoff decisions with
Lean. Service creation, removal, login behavior and manual migration are
tested separately.

[ReleaseTrust.lean](ReleaseTrust.lean) checks a model of the two approval
decisions. Both refer to the same installer and to distinct keys. The
offline authority must be pinned. All metadata must match the
deterministic parse of the installer for the selected platform. The
release must be within the 30-day window at the check. The first second is included and the expiry
second is excluded. An activation also requires the running body to
match, the approved installer to pin the archive and the release signer
to authenticate it. A former signer is excluded when every installer
approved for it is below the recorded floor or out of time. Simply
publishing a new signer does not revoke every old approval.

[SavedFloor.lean](SavedFloor.lean) separates interruption before any
receipt, after recording approval, after writing the mirror, and after
activation. Once approval is recorded, a stale mirror cannot lower the
floor. That exact receipt still passes the record check on retry.
Authentication, time and asset checks must still pass independently.

[UpdateLog.lean](UpdateLog.lean) considers arbitrary sequences of these
decisions. A refused request leaves both records alone. Later activations
preserve the enrolled authority and cannot lower the recorded minimum,
even if the first attempt stopped before execution. Equal builds must
have equal installer digests. Concluding that the bytes are identical
requires binding of the digest for the compared installers.

[Hybrid.lean](Hybrid.lean) refines the offline decision into Ed25519
and SLH-DSA decisions for a single enrolled pair and installer. The
bootstrap model only returns bytes for the expected build and digest
while all three signatures are accepted. The trace result carries
these approvals and archive checks through retries. If the hash-based
authority has withheld approval for every installer using the old
signer at or above a saved replacement build, no continuation can
launch that signer, even if execution stopped after the save.

[Independent.lean](Independent.lean) checks ordering of all canonical
three-component release numbers. Two verified responses accepted for
the same witness session cannot serve a different pair or challenge.
The witness checks both within a half-open 30-minute window. Recovery
alone gives neither installer approval. For an enrolled node, every
activation across interruptions and retries uses bytes reconstructed by
both roles. The build exceeds the previous release recorded independently
by each and respects the node's own floor. The two signer histories need
not arrive together or even agree.

This model assumes that verified statements identify the correct key,
role, subject and complete bytes, and that the signing record faithfully
describes the review. It does not prove that different people or devices
were used, that a receipt came from a backup, or that an operator knew
the latest published tag. The candidate supplies an issue time, which
still needs independent comparison with the run record. The model checks
the declared policy, with the Go implementation exercised separately.

[Site.lean](Site.lean) covers the publishing decision separately. Under
binding of the compared file, configuration and policy digests, a checked
handoff binds both signed subjects for the same run. Filtering the one
rotating checkpoint preserves every entry of each other path, including
absence, order and multiplicity, across any number of accepted refreshes.
All wallet entries are fixed. The model takes canonical, unambiguous
paths, checked identities, same-run provenance and exact digest comparisons
as inputs. It does not establish correct parsing, workflow or provider
behavior, a trustworthy checkpoint, independent approval or what a browser
eventually receives. The projection pins the implementation and both
workflows and runs the corresponding local candidate and workflow tests.
Four negative examples separately require rejection of a changed page,
a wallet exemption, a different attempt and a post-verification pin change.

## What runs

Run `bash scripts/check-ledger.sh` from the repository root. The
[projection](project.py) checks source digests, runs verifier and
candidate checks with disposable keys, tests publication receipts
using a local stand-in for the hosting service, and extracts six shell
functions for checking local records. The approval tests require
OpenSSL and jq. They run no live release or installation.

The [offline projection](offline_test.go) compares the Go tag encoding,
time boundaries and exact tag and digest confirmation with Lean at
selected inputs. The pinned approval tests also recover both roles
with disposable keys, compare the reconstructed candidate with the
release pinning procedure, check the archive layout and run the actual
publication verifier. The negative checks include a replayed challenge,
a response at expiry, a different key pair, recovery offered as approval,
a different rebuild and a stale version.

The [comparison](UpdateCases.lean) checks 240 shell decisions covering
six combinations of mirror, receipt and running version. Each exercises
install and updater mode, two authority labels, two sets of installer
bytes and five build numbers. These shell checks use well-formed
records and synthetic labels. They isolate the local version and
identity rules. A separate example proves that a still-authenticated
old build is below the floor while a replacement signed by a
different key can complete after an interruption. Changing only the
claimed build or key makes the metadata inconsistent. A valid bootstrap
must succeed. Twenty negative cases for numbered releases must be rejected,
including a missing signature from either member of the offline pair
and a different expected version or digest.

## Published node inventory

[Inventory](Inventory.lean) models the pre-publication version check and
the final receipt. Only one matching unpublished draft is exempt from
the comparison with every previously numbered version. Other drafts
stay in the comparison. The selected offline policy checks a signed
association between the installer, version, revision, run and artifact.
[The offline result](Choice.lean) requires that association, the pinned
release signature, both approval signatures and a current issue time.
One maintainer may control all three keys. The separate team rule checks
for an approving account distinct from the publisher and both recorded
build actors only when team review is selected.

The expected and observed file rows are in canonical name order. The
signed subjects may arrive in any order. The checker compares their
multiplicity too. The proof establishes the same complete list of
uploads before and after publication. Looking up a name in the approved
set and in the signed subjects determines the same digest. Identifying
the uploaded file by name or by upload ID determines the same file,
length and ID in both observations.

The [examples](InventoryCases.lean) exercise a reordered statement and
an older draft. The checker rejects missing or repeated subjects, an
ambiguous filename, altered digests and lengths, swapped uploads,
unrelated decisions and changed version history. The 28-file inventory
test runs the publisher in team mode against a simulated hosting service.
The disconnected release test separately exercises the offline bundle and
publication check before a draft exists. Neither test demonstrates an
end-to-end production publication.

This assumes complete API responses, correct parsing, fixed release
identity, matching uploaded content, verified bundle context, a verified
provider statement and trustworthy local inputs. The model uses
canonical version codes.
The pre-publication read and publication are separate operations. A
failed receipt after publication can report a discrepancy but cannot
undo the publication. Distinct account identifiers alone do not
establish separate human control.

## Rebuilding the node and dashboard

[Rebuild](Rebuild.lean) compares named results for both programs at
one node revision, dashboard pin and native target. A read describes
the host, Go target and exact Go version read from each executable. A missing result is
represented by `none`. The model requires at least two observations.

`completeBuilds` proves that the fold accepts exactly when every
observation reports the selected inputs and both chosen digests.
An additional matching run cannot erase a disagreement. The
[comparison cases](RebuildCases.lean) check the two-job Linux amd64
workflow on 81 combinations of the four named files. Each file is
missing or holds one of two valid labels. The projection runs the
pinned comparison commands in a fresh directory for each case. The
kernel checks the full decision table. Separate negative examples put
a different revision, dashboard pin, platform, host, Go target, compiler
or program result between two otherwise matching builds.

`rebuiltPublication` relates that comparison to the checked inventory.
Fix a version, target and canonical packing procedure. Assume the
reconstructed archive belongs to the expected local inventory for
the same revision. Every accepted build then identifies the same
archive under that procedure, with a unique live upload of that name,
the same draft upload and a signed subject for its digest.

That last step requires the actual reconstruction and inventory check.
A successful comparison by itself gives no publication authority. The
model assumes binding of the compared digests, correct observation of
the build inputs and metadata, and deterministic packing. It does not
verify compilation, platform support, builder independence or the
provider. The modeled comparison covers Linux amd64. The macOS and
Windows checks run separate builds and compare actual binaries. Their
build scripts and filename helper are pinned here. The model does not
establish their reproducibility.

## What the installer still requires

The installer model starts after parsing and assumes a trusted initial checker
and local pin, correct signature and archive checks, correct time at
verification, local file integrity, serialized final checks, and atomic
durable replacement of each record in the stated order. It models a
successful handoff to the approved binary without proving operating
system execution. The extracted checks and Go tests are finite tests.
The proof does not translate the complete shell program, verify key
custody, certify a particular signing decision, prove freshness of the
latest release, or protect a machine running a legacy updater. Only
numbered releases with a separately pinned approval pair are in scope.
