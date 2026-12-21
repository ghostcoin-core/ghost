# What the frozen Guard can pay

The Lean check starts with the 348 runtime bytes in the pinned node.
`program` assembles back to those bytes. The three jump destinations,
instruction widths and final stops are checked by the kernel. The
interpreter executes the straight-line blocks and checks every branch.
For a successful call the following conclusions hold in this model.

* A release needs the exact selector and length. Both conditions must
  hold at the same time, at least 8,640 blocks and at least 259,200
  seconds from the stored opening. A wrapped sum is rejected. The
  two time checks agree with checked 64-bit addition in the wallet for
  64-bit chain clocks. The upper 96 instruction bits must be clear.
* There is exactly one state-changing call, to the escrow native with
  zero call value. In a release its payload names the same marker,
  the stored destination and the whole remaining amount.
* A cancellation must obtain the marker and the settlement from the
  running action. It forwards the original commitment, salt and padded
  note, and requests exactly the balance after the debit. The native
  must accept. A debit that uses the whole balance leaves no valid
  recommit. A failed inner call can still cost the action debit.
* Under the [slot ledger](../policy/README.md) assumptions, either
  successful operation closes the slot. No later successful request
  against that same retained slot is possible. A branch that rolls
  back the operation is outside that claim.

Run `bash scripts/check-ledger.sh` with an optional local node repository.
The gate also executes the node's Guard tests, including both orders of
release and cancellation, factory deployment, both deadlines, and the
native action checks. The separate `scripts/check-guard-client.sh`
compares the client with the linked node.

## Scope

The interpreter covers this program's opcodes and its fixed control
flow. It records writes and calldata copies in order and reads only the
complete native output words that the program loads. A new unsupported
load stops the model. Call transcripts are newest first. The theorem
checks compare the final ABI words and the full copy operation.

The assumptions include correct opcode behavior, canonical word and
calldata reads, enough gas to execute the path, accurate header and
slot responses, faithful journals and the native permission checks.
A successful static call must supply its specified output. A failed
call takes the failure branch. The model accounts for call success as
an input and omits the gas meter. It does not prove the EVM, native
implementation, wallet binary, deployment or action authorization.
The Go source checks lock the reviewed mapping and detect drift. The
client check reads the two clock conditions in source. The example
successes use fixed native responses. The native VM tests provide a
separate execution check.

These results concern the specific bytecode. They neither activate a
policy nor claim that a policy is deployed on a particular chain.
