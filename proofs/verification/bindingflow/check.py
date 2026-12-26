"""Check the ordered group, ledger and receipt proofs after blocksettlement."""

from pathlib import Path
import runpy
import shutil
import sys


HERE = Path(__file__).resolve().parent
settlement = runpy.run_path(str(HERE.parent / "blocksettlement/check.py"))
bridge = settlement["bridge"]
require = bridge["require"]

MODULES = ("Order Nonce Coverage Gas Queue Receipts Final Sample Events Checked Cached "
           "Evidence Stream Capacity").split()
REQUIRED = {"Ghost.BindingFlow." + name for name in (
    "tariff identity chargeCases exactCharge chargeBounds checkIff scanAppend validAppend "
    "finalCount inRange atPosition strictOrder noRepeat batchIff nonempty orderedKeys projected "
    "unchanged gasRoom slot signedBatch ordinary splitDue countBounds exactGas noRescue "
    "safeAfter escrowUnchanged fits capacity lossExact conservation atGate actionCount length "
    "guards bindings queue paired processorSuccess actionFields cumulative count run receiptSlot "
    "forwarded commitments mismatch lastGas lastReservation mixedCapacity finalBalances "
    "noOverflow atLimit full settled"
).split()} | {"Ghost.BindingFlow.Sample." + name for name in (
    "agreement used accountDelta single pair interleaved repeated pairedBlock everyObservation "
    "savedRead restored replayExact compareExact checked found parentTotal observedTotal "
    "observedNonces coded observedReceipts ticketSlot noLater located samePayment snapshot "
    "directSound directComplete directExact combined ticketCount maximum capacityFromGas"
).split()}


def compile_module(work, name):
    out = bridge["run"]([*bridge["LEAN"], "-o", name + ".olean", name + ".lean"],
                        work, LEAN_PATH=str(work))
    return bridge["check_axioms"](out, name)


def prerequisites(work):
    # This directory is a direct sibling of the freshly checked settlement
    # stage. All imported sources must match, including generated tables.
    previous = work.parent / "blocksettlement"
    for name, source in settlement["closure"]().items():
        src = previous / source.name
        require(src.read_bytes() == source.read_bytes(), "Different checked source " + name)
        shutil.copyfile(src, work / source.name)
        shutil.copyfile(previous / (name + ".olean"), work / (name + ".olean"))

    # Preserve module order and disambiguate ReadFields from receiptread.
    for package, modules in [
        ("layers", "LayerEquations ActiveWires LayerModel ActiveExecution ChildLinks OrderedBatches"),
        ("signed", "SignatureLayout SignatureLayers"),
        ("layers", "BindOrder"),
        ("signed", "SignedOrder KeyBytes SignatureContent ApprovedInput"),
        ("rootwire", "RootLayout"),
        (".", "FrameLayout StatementHeaders ReadFields DomainPacket AdapterOrder FrameReader"),
        ("rootwire", "RootLengths RootFields NetworkOrder ProofRoute"),
        ("registry", "LiveBinding RootCursor RootCoverage PublicBlock"),
        ("payment", "PaymentBytes PaymentWire PaymentTag PaymentProof PaymentExecution"),
    ]:
        for name in modules.split():
            path = HERE.parent / package / (name + ".lean")
            require(not (work / path.name).exists(), "Module collision " + name)
            shutil.copyfile(path, work / path.name)
            compile_module(work, name)


PREAMBLE = """import BindingCapacity
open Ghost Ghost.BindingFlow Ghost.BindingFlow.Sample

def edit (x : Observation) (f : Wire → Wire) := {x with payments := x.payments.map f}
def message (x : Observation) (f : Order → Order) :=
  edit x fun p => {p with order := f p.order}
def readEdit (f : Ticket → Ticket) := {one with receipts := one.receipts.map f}
"""

FALSE = [
    ("NoRootMembers", "direct {one with payments := [], bindings := []} = true",
     "a root with no members"),
    ("RootOrder", "direct {two with bindings := two.bindings.reverse} = true",
     "keeping a reordered root"),
    ("Unlisted", "direct {two with bindings := two.bindings.tail} = true",
     "omitting the first binding"),
    ("Repeat", "direct {one with payments := one.payments ++ one.payments, "
     "bindings := one.bindings ++ one.bindings} = true", "reusing a payer nonce"),
    ("Network", "direct {one with network := one.network + 1} = true", "a different network"),
    ("Declared", "direct (message one fun o => {o with declared := 3}) = true",
     "changing only the declared scheme"),
    ("Key", "direct (edit one fun p => {p with key := 0}) = true", "a missing carried key"),
    ("Message", "direct (edit one fun p => {p with computed := p.computed + 1}) = true",
     "changing the observed transaction digest"),
    ("Next", "direct (message one fun o => {o with nonce := o.nonce + 1}) = true",
     "skipping the expected nonce"),
    ("Wrap", "direct (message one fun o => {o with nonce := 2^64 - 1}) = true",
     "wrapping the transaction nonce"),
    ("Under", "direct (message one fun o => {o with limit := 42023}) = true",
     "a gas limit one short"),
    ("Above", "funds {one with limit := 42023} = true", "overdrawing the block pool"),
    ("Reserve", "funds {two with limit := 84048} = true",
     "ignoring the last transaction reservation"),
    ("Fee", "funds (message one fun o => {o with cap := one.base - 1}) = true",
     "a cap below the base fee"),
    ("Balance", "funds (message one fun o => {o with amount := 2^200}) = true",
     "spending more than the current balance"),
    ("WrongBill", "readback {one with used := 83744} = true",
     "charging a binding as a raw account message"),
    ("WithoutRoot", "readback {one with receipts := one.receipts.tail} = true",
     "losing the first receipt"),
    ("BadKind", "readback (readEdit fun t => {t with kind := 0x52}) = true",
     "using the raw account receipt type"),
    ("BadStatus", "readback (readEdit fun t => {t with status := 0}) = true",
     "reporting a failed payment"),
    ("BadCumulative", "readback (readEdit fun t => {t with cumulative := 1}) = true",
     "changing cumulative gas"),
    ("BadPrice", "readback (readEdit fun t => {t with price := t.price+1}) = true",
     "changing observed prices"),
    ("RootCharge", "readback (readEdit fun t => {t with used := 42024}) = true",
     "charging the public root"),
    ("Reward", "readback {one with reward := one.reward + 1} = true",
     "adding one unit to the block reward"),
    ("Coinbase", "readback {one with miner := 0} = true", "an untracked beneficiary"),
    ("Stale", "readback {one with after := one.before} = true",
     "reading pre-block accounts as final"),
    ("Ceiling", "714 * 42024 ≤ 30000000", "fitting 714 ordinary payments"),
]


def check(work):
    require(work != HERE and not list(work.glob("*.olean")), "Use a fresh binding directory")
    require({p.stem for p in HERE.glob("*.lean")} == {"Binding" + n for n in MODULES},
            "Review binding modules")
    prerequisites(work)
    seen = set()
    for suffix in MODULES:
        name = "Binding" + suffix
        source = HERE / (name + ".lean")
        dest = work / source.name
        if suffix == "Events":
            require(dest.read_bytes() == source.read_bytes(), "Review observed transfers")
        else:
            shutil.copyfile(source, dest)
        seen.update(compile_module(work, name))
    require(seen == REQUIRED, f"Review binding results {sorted(seen ^ REQUIRED)}")
    large = compile_module(work, "BindingLarge")
    require(large == {"Ghost.BindingFlow.Sample.wholeBlock", "Ghost.BindingFlow.Sample.recordedMaximum"},
            "Missing capacity verification")
    # A subsequent package can reuse these exact sources and objects.
    # Keep negative examples separate from modules such as Index and Order.
    cases = [("RejectBinding" + name, claim, reason) for name, claim, reason in FALSE]
    require(not any((work / (name + ".lean")).exists() for name, _, _ in cases),
            "Negative control would overwrite a checked module")
    bridge["reject_examples"](work, PREAMBLE, cases)
    print(f"Checked {len(seen)} binding results, the generated 713-payment block and "
          f"{len(FALSE)} negative controls.")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
