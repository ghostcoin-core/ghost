# Numbered node update policy

This check covers the proposed numbered installer for Linux and macOS.
It does not enroll an authority, authorize a release or change a node.
The selected node source still has an unconfigured approval key. Its
existing deployed versions may use different update policies.

## What the results say

[Installer.lean](Installer.lean) takes the higher of the approval record
and compatibility build number. It requires at least that number and
the running check's minimum. Equality with the recorded floor requires
the same approval record, including the installer digest. A machine with
only a legacy build number needs a strictly newer release for migration.
Automatic checks cannot enroll a missing authority.

[ReleaseTrust.lean](ReleaseTrust.lean) checks a model of the two approval
decisions. Both refer to the same installer and to distinct keys. The
offline authority must be pinned. All metadata must match the deterministic parse of the installer for
the selected platform. The release must be within the
30-day window at the check. The first second is included and the expiry
second is excluded. An activation also requires the running body to
match, the approved installer to pin the archive and the online signer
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

## What runs

Run `bash scripts/check-ledger.sh` from the repository root. The
[projection](project.py) checks source digests, runs the node's existing
approval verifier test using temporary signing fixtures, and extracts
only six shell functions for checking local records. No updater, node,
network request or installation runs in these fixtures.

The [comparison](UpdateCases.lean) checks 240 shell decisions covering
six combinations of mirror, receipt and running version. Each exercises
manual and automatic mode, two authority labels, two sets of installer
bytes and five build numbers. These shell checks use well-formed
records and synthetic labels. They isolate the local version and
identity rules. A separate example proves that a still-authenticated old build is
below the floor while a replacement signed by a different key can
complete after an interruption. Changing only the claimed build or key
leaves the parsed metadata inconsistent and fails. Ten deliberately
wrong examples must be rejected.

## What still requires trust

The model starts after parsing and assumes a trusted initial checker
and local pin, correct signature and archive checks, correct time at
verification, local file integrity, serialized final checks, and atomic
durable replacement of each record in the stated order. It models a
successful handoff to the approved binary without proving operating
system execution. The extracted checks and Go tests are finite tests.
The proof does not translate the complete shell program, verify key
custody, certify a particular signing decision, prove freshness of the
latest release, or protect a machine running a legacy updater. Only
numbered releases with an independent authority are in scope.
