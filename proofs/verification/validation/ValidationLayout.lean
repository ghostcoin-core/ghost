-- Generated from the typed node by project.go.
import ValidationTypes

namespace Ghost.Validation

def gasPerBlob : Nat := 131072

def rootFields : Fields :=
  [(.coinTreeRoot, false),
   (.dataTreeRoot, false),
   (.dataMarkerRoot, false),
   (.coinLookupRoot, true),
   (.dataLookupRoot, true),
   (.coinMarkerRoot, true),
   (.lookupDigest, true)]

def presenceOrder : List Field :=
  [.coinTreeRoot,
   .dataTreeRoot,
   .dataMarkerRoot,
   .coinLookupRoot,
   .dataLookupRoot,
   .coinMarkerRoot,
   .lookupDigest]

def randomXUncles (count : Nat) := decide (count > 0)

def supportedBodyFields (b : Body) := b.withdrawalsHash = none ∧ b.blobGas = none

def bodyChecks (b : Body) : List (Option Fault) :=
  [issue b.known .known] ++
  [issue b.engineReject .uncles] ++
  [compareValues b.uncleHash .uncleHash] ++
  [compareValues b.txHash .txHash] ++
  [withdrawals b] ++
  [firstSidecar 0 b.txs] ++
  [blobCheck gasPerBlob b] ++
  [ancestor b]

def stateChecks (s : Post) : List (Option Fault) :=
  [compareValues s.gas .gas] ++
  [compareValues s.bloom .bloom] ++
  [compareValues s.receipts .receipts] ++
  [issue s.policy .policy] ++
  treeChecks rootFields s.roots ++
  [compareValues s.stateRoot .stateRoot]

end Ghost.Validation
