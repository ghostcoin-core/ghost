-- Generated from the typed body, receipt and RLP control flow.
import ReceiptReaders
import HistoryRecordCopy

namespace Ghost.HistoryCallback

def attempt (count bytes : Nat) := decide (count > 0 ∧ count ≤ bytes / 4)
def capacity (count : Nat) := count + 1
def grows (index room : Nat) := decide (index ≥ room)
def emptyBody (count : Nat) := decide (count = 0)
def mismatch (received count : Nat) := decide (received ≠ count)

end Ghost.HistoryCallback
