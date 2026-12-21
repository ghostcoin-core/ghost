import MarkerStep

/- Phases in snapshot order and the source continuation on an error.
   Header, proof and balance checks precede these programs. -/
namespace Ghost.Journal

inductive Phase where
  | appendLeaf | location | position | mark | creditTotal | debitTotal
  | debitSender | payRecipient | tipMiner | receipt
  deriving DecidableEq

inductive Recovery where
  | direct
  | restore
  | infallible
  deriving DecidableEq

abbrev Program := List (Phase × Recovery)

def coinDeposit : Program :=
  [(.appendLeaf, .direct),
   (.location, .restore),
   (.creditTotal, .restore),
   (.receipt, .infallible),
   (.debitSender, .infallible)]

def dataDeposit : Program :=
  [(.appendLeaf, .direct),
   (.location, .restore),
   (.creditTotal, .restore),
   (.debitSender, .infallible),
   (.receipt, .infallible)]

def coinSpend : Program :=
  [(.appendLeaf, .direct),
   (.location, .restore),
   (.position, .restore),
   (.mark, .restore),
   (.debitTotal, .restore),
   (.payRecipient, .infallible),
   (.tipMiner, .infallible),
   (.receipt, .infallible)]

def dataSpend : Program :=
  [(.mark, .restore),
   (.debitTotal, .restore),
   (.tipMiner, .infallible),
   (.receipt, .infallible)]

def coinTree : Spend.Address := 0x67686f7374000000000000000000000000000001
def dataTree : Spend.Address := 0x67686f7374000000000000000000000000000002
def totals : Spend.Address := 0x67686f7374000000000000000000000000000006

end Ghost.Journal
