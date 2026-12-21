# Can a retry pay twice from the same coin or spend the change?

A node may take a reveal before the reply reaches the sender. A later scan
may already show the change. The page keeps the identity of the original
coin through new proofs for that payment. A different coin fails the
comparison. Resending bytes and paying again are separate events.

## How the results join

1. [PinnedInput](PinnedInput.lean) starts with the current unspent coin
   selected from each restore. The first successful preparation pins its
   tree, position, number and amount. Every later successful preparation
   must match all four and cover the payment plus its new fee. For a
   positive fee even a change coin with identical other fields has less
   value and cannot be substituted. The proof allows extra attempts
   after a failure, so it also covers early termination.
2. [SelectedPayment](SelectedPayment.lean) filters the selected branch's
   actual winning uses in the model by input, amount out and candidate
   fees. The list is a subset of the retained uses of one opening. The
   [branch theorem](../branches.md) bounds that list by one even after
   branch changes. Given the pin, its reported value and a stable marker,
   gross value is at most the original coin, public payment is at most the
   request, and a previously spent input contributes nothing. Duplicate
   records of one attempt cannot increase the bound.
3. [RetryStep](RetryStep.lean) and [RetryHistory](RetryHistory.lean)
   model the controller separately. In one request each dispatch has
   a distinct increasing proof and send index pair. It requires a current
   fee and proof, and a public checkpoint age below 1,024 blocks where
   applicable. Each proof permits at most five sends. A price change
   and a moving head spend different retry budgets. With defaults, even
   ignoring elapsed time, there are at most 202 preparation rounds and
   1,010 sends. These are loose worst-case bounds, never performance
   targets. A receipt goes on to settlement checks. A general error or
   inconsistent identifier stops automatic resubmission.

## Evidence and assumptions

Run `scripts/check-spend-once.sh --openings` as described in the
[opening checks](../openings.md). [The projection](project.py) verifies
source digests, extracts the page's public retry functions and runs the
[local driver](capture.mjs). Its 21 scenarios use synthetic responses,
opaque proof identifiers and local callbacks. The driver checks the
envelope bytes against the identifier. [RetryCases](RetryCases.lean)
compares the sequence of identifiers sent in each case, including the
last allowed send, a changed coin, a timeout and a changed fee. [The
checker](check.py) also requires six incorrect claims to fail.

The page's four fields are a locator. The theorem requires the same
network and bearer key, an authenticated scan and a faithful correspondence
between that locator and the original opening. It also requires the
verified-statement and marker assumptions of the branch proof. The kernel
does not translate the JavaScript, validate secrets, establish confirmation
depth or guarantee a response time. Uses observed on mutually exclusive
branches are never added together.
