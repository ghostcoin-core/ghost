# Does the amount on the page survive the trip to the client?

The page accepts up to 18 fractional digits. The smallest positive payment
is 0.000000000000000001 SPECTER. The largest amount a coin can hold is
79228162514.264337593543950335 SPECTER. A fee or the minimum deposit policy
can make an otherwise representable transaction unavailable.

## Results

- [Decimal](Decimal.lean) starts with the two lists of decimal digits after
  the page has trimmed and matched the syntax. A missing decimal point has
  an empty fractional list. The parser pads on the right and uses integer
  arithmetic. It rejects a nineteenth fractional digit and amounts above
  the 96-bit limit. The payment step also rejects zero.
- [Radix](Radix.lean) and [Trim](Trim.lean) justify the fixed-width digits,
  removal of redundant zeros and exact reconstruction. For every amount
  in range, parsing its display recovers exactly the same number of base
  units. Two different amounts cannot have the same display. A user may
  type additional leading zeros or insignificant trailing zeros.
- [PaymentWord](PaymentWord.lean) and [UniqueBytes](UniqueBytes.lean) check
  the 32-byte big-endian encoding. The first 20 bytes are zero for every
  admissible amount. The browser word and the client's zero-extended
  128-bit representation agree. For a list of actual bytes the reader
  accepts a given amount if and only if it is in range and the list is
  exactly its canonical encoding. This also rules out silent truncation.

## Evidence and scope

Run `bash scripts/check-ledger.sh /path/to/node-checkout` from the repository
root. The [browser comparison](project.mjs) captures buffers for commitment
creation, a partial reveal and the account payment check at 371 distinct
amounts. The arithmetic is real. A recorder replaces the outgoing module
call. The [Rust comparison](client.rs) consumes those buffers with the
[extracted readers](project.py) including the actual amount type and
account fields. It checks the output, fee and input separately and requires
the last byte to be consumed. The surrounding fields use fixed public
placeholders. Some combinations are intentionally outside payment policy.

[UnitChecks](UnitChecks.lean) also computes the digits and bytes for 18
representative cases from the running browser code. [The checker](check.py)
requires the declared results and six failing controls. Source digests
require review if the implementations change.

The formal model starts at digit lists and byte values. The syntax matcher,
JavaScript runtime, compiler and mapping of operations to these functions
remain trusted. These tests do not sign or send a transaction. Verification
of a returned signature, selection of fees, inclusion and settlement are
separate properties.
