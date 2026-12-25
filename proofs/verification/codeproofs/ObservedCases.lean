/- Mechanically generated from live Rust, Plonky3, and Go differential test runs
   by project.py. Do not edit by hand; regenerate via project.py. -/

import ExtractedRust
import ExtractedGo
import GoCoreProofs

namespace Ghost.CodeProofs.Observed

open Ghost.CodeProofs.Go

def obsRustAmount : List (Option Nat × Bool) := [
  (none, true),
  ((some 0), false),
  ((some 1), false),
  ((some 19), false),
  ((some 20), true),
  ((some 31), true)
]

def obsRustLimbs : List (Nat × Nat × Nat × Nat × Nat) := [
  (0, 0, 0, 0, 0),
  (1, 42852, 18275, 12604, 11973),
  (2, 46771, 29477, 41170, 41660),
  (3, 3552, 1243, 2131, 177),
  (4, 0, 0, 0, 0),
  (5, 0, 0, 0, 0)
]

def obsRustCarries : List Nat := [0, 0, 1, 0, 0]

def obsRustRevealV2Summary : List Nat := [655, 1, 9, 1, 34, 85, 0, 0, 102, 119, 119]

def obsRustRevealV2Digest : List Nat := [251, 237, 243, 123, 14, 244, 138, 133, 58, 112, 62, 211, 52, 75, 133, 173, 227, 196, 120, 232, 61, 175, 16, 246, 146, 165, 27, 80, 230, 106, 115, 117]

def obsRustBBFromU8 : List (Nat × Nat × Nat) := [
  (0, 0, 0),
  (1, 268435454, 1),
  (2, 536870908, 2),
  (17, 536870876, 17),
  (127, 1879047922, 127),
  (255, 2013265377, 255)
]

def obsRustBounded : Bool × Bool × Bool := (true, false, false)

def obsRustEF8Mul : List Nat := [6131, 6949, 8135, 6457, 6225, 5369, 3587, 567]

def obsInterpShift : Nat := 7
def obsInterpGen : Nat := 1728404513
def obsInterpOnDomain : List Nat := [37, 0, 0, 0, 0, 0, 0, 0]
def obsInterpZero : List Nat := [31, 0, 0, 0, 0, 0, 0, 0]
def obsInterpAdjusted : List Nat := [568947064, 295828381, 1326457669, 399469844, 381864459, 868379861, 1888215301, 630221910]
def obsInterpInvN : List Nat := [1509949441, 0, 0, 0, 0, 0, 0, 0]
def obsInterpInvNGN : List Nat := [1649980848, 0, 0, 0, 0, 0, 0, 0]
def obsInterpInvZ : List Nat := [1516677, 1556552278, 1030295831, 865318607, 460027837, 1678912420, 1915560665, 913859788]
def obsInterpDiffs : List (Nat × List Nat) := [
  (7, [330658715, 296515367, 1181720007, 1750701720, 399791419, 141514855, 944759879, 1371682889]),
  (19236065, [1522313686, 1750752930, 178722799, 1627282784, 1587929034, 331927024, 1876985566, 677924500]),
  (2013265914, [530550582, 1097600581, 1362116462, 36268522, 324058987, 1353008096, 197541065, 299076521]),
  (1994029856, [1281232103, 1571828031, 1808054558, 1497615377, 1241213239, 141306396, 1640070130, 742138457])
]

def obsRustFolderAcc : List Nat := [64675, 27933, 6852, 2033, 3603, 4439, 5321, 6569]

def obsGoRewards : List (GoParams × Nat × Nat) := [
  (Launch30s, 0, 0),
  (Launch30s, 1, 6923560000000000000),
  (Launch30s, 2, 6923557717349076136),
  (Launch30s, 100, 6923334021209237851),
  (Launch30s, 2102399, 3461782282652052726),
  (Launch30s, 2102400, 3461781141325838219),
  (Launch30s, 2102401, 3461780000000000000),
  (Launch30s, 4204801, 1730890000000000000),
  (Launch30s, 10512001, 216361250000000000),
  (Launch30s, 12614401, 200000000000000000),
  (Launch30s, 536112001, 200000000000000000),
  (Launch30s, 18446744073709551615, 200000000000000000),
  (Launch60s, 0, 0),
  (Launch60s, 1, 13847120000000000000),
  (Launch60s, 2, 13847110869397809694),
  (Launch60s, 100, 13846216099588441641),
  (Launch60s, 1051199, 6923569130611221205),
  (Launch60s, 1051200, 6923564565304105452),
  (Launch60s, 1051201, 6923560000000000000),
  (Launch60s, 2102401, 3461780000000000000),
  (Launch60s, 5256001, 432722500000000000),
  (Launch60s, 6307201, 400000000000000000),
  (Launch60s, 268056001, 400000000000000000),
  (Launch60s, 18446744073709551615, 400000000000000000)
]

def obsGoTimestamps : List (Nat × Nat × Nat × TimestampResult) := [
  (0, 0, 0, TimestampResult.errNotAfterParent),
  (0, 1, 0, TimestampResult.ok),
  (0, 30, 0, TimestampResult.ok),
  (0, 31, 0, TimestampResult.errTooFarAhead),
  (100, 100, 100, TimestampResult.errNotAfterParent),
  (100, 101, 70, TimestampResult.errTooFarAhead),
  (100, 101, 71, TimestampResult.ok),
  (100, 130, 100, TimestampResult.ok),
  (100, 131, 100, TimestampResult.errTooFarAhead),
  (9223372036854775806, 9223372036854775807, 18446744073709551615, TimestampResult.ok),
  (9223372036854775807, 9223372036854775808, 18446744073709551615, TimestampResult.errOverflow),
  (0, 18446744073709551615, 18446744073709551615, TimestampResult.errOverflow)
]

def obsGoWindowStarts : List (Nat × Nat) := [
  (0, 0),
  (1, 0),
  (2, 0),
  (3, 0),
  (4, 4),
  (5, 4),
  (7, 4),
  (8, 8),
  (999, 996)
]

def obsGoWindowFees : List (Int × Nat × Except FeeError GoFee) := [
  ((0 : Int), 26614792, Except.ok { price := 1, basePart := 26614792, burn := 26614792, tip := 2661480, total := 29276272 }),
  ((1 : Int), 26614792, Except.ok { price := 2, basePart := 53229584, burn := 53229584, tip := 5322959, total := 58552543 }),
  ((100 : Int), 26614792, Except.ok { price := 113, basePart := 3007471496, burn := 3007471496, tip := 300747150, total := 3308218646 }),
  ((1000000000 : Int), 26614792, Except.ok { price := 1125050001, basePart := 29942971766214792, burn := 29942971766214792, tip := 2994297176621480, total := 32937268942836272 }),
  ((777777777 : Int), 26333252, Except.ok { price := 875038888, basePart := 23042619547503776, burn := 23042619547503776, tip := 2304261954750378, total := 25346881502254154 }),
  ((-1 : Int), 26614792, Except.error FeeError.baseFee)
]

def obsGoCoverGas : List (Nat × Nat × Int × Nat × Except FeeError (Nat × Nat)) := [
  (1125050001, 32937268942836272, (-1 : Int), 26614792, Except.error FeeError.baseFee),
  (1125050001, 32937268942836272, (0 : Int), 26614792, Except.ok (29942971766214792, 2994297176621480)),
  (1125050001, 32937268942836272, (1000000000 : Int), 26614792, Except.ok (29942971766214792, 2994297176621480)),
  (1125050001, 32937268942836272, (1125050001 : Int), 26614792, Except.ok (29942971766214792, 2994297176621480)),
  (1125050001, 32937268942836272, (1175050001 : Int), 26614792, Except.ok (31273711366214792, 1663557576621480)),
  (1125050001, 32937268942836272, (2250100002 : Int), 26614792, Except.error FeeError.revealCover)
]

def obsGoDecodeReveal : List (Nat × Nat × Nat × Bool × Except RevealDispatchError (Nat × Nat)) := [
  (80, 1638987, 2, false, Except.ok (2, 26614792)),
  (80, 1638747, 1, true, Except.ok (1, 26333252)),
  (81, 1638987, 2, false, Except.error RevealDispatchError.length),
  (80, 128, 2, false, Except.error RevealDispatchError.length),
  (80, 1638987, 1, false, Except.error RevealDispatchError.version),
  (80, 1638747, 2, true, Except.error RevealDispatchError.version),
  (80, 1638987, 2, true, Except.error RevealDispatchError.zeroTag)
]

def obsGoReadAmount : List (Nat × Option Nat × Bool) := [
  (32, none, true),
  (32, (some 0), false),
  (32, (some 19), false),
  (32, (some 20), true),
  (32, (some 31), true),
  (31, none, false)
]

def obsGoEscrow : List (GoEscrowSlot × EscrowOp × Except EscrowError (GoEscrowSlot × Bool)) := [
  ({ openFlag := true, actionNonce := 0, remaining := 1000, out := 1000, paid := 0, recommitted := 0, actionDebits := 0, forfeited := 0 }, EscrowOp.pay 250, Except.ok ({ openFlag := true, actionNonce := 0, remaining := 750, out := 1000, paid := 250, recommitted := 0, actionDebits := 0, forfeited := 0 }, true)),
  ({ openFlag := true, actionNonce := 0, remaining := 750, out := 1000, paid := 250, recommitted := 0, actionDebits := 0, forfeited := 0 }, EscrowOp.pay 0, Except.error EscrowError.amount),
  ({ openFlag := true, actionNonce := 0, remaining := 750, out := 1000, paid := 250, recommitted := 0, actionDebits := 0, forfeited := 0 }, EscrowOp.pay 751, Except.error EscrowError.amount),
  ({ openFlag := true, actionNonce := 0, remaining := 750, out := 1000, paid := 250, recommitted := 0, actionDebits := 0, forfeited := 0 }, EscrowOp.recommit 300, Except.ok ({ openFlag := true, actionNonce := 0, remaining := 450, out := 1000, paid := 250, recommitted := 300, actionDebits := 0, forfeited := 0 }, true)),
  ({ openFlag := true, actionNonce := 0, remaining := 450, out := 1000, paid := 250, recommitted := 300, actionDebits := 0, forfeited := 0 }, EscrowOp.debit 0, Except.ok ({ openFlag := true, actionNonce := 1, remaining := 450, out := 1000, paid := 250, recommitted := 300, actionDebits := 0, forfeited := 0 }, true)),
  ({ openFlag := true, actionNonce := 1, remaining := 450, out := 1000, paid := 250, recommitted := 300, actionDebits := 0, forfeited := 0 }, EscrowOp.debit 150, Except.ok ({ openFlag := true, actionNonce := 2, remaining := 300, out := 1000, paid := 250, recommitted := 300, actionDebits := 150, forfeited := 0 }, true)),
  ({ openFlag := true, actionNonce := 2, remaining := 300, out := 1000, paid := 250, recommitted := 300, actionDebits := 150, forfeited := 0 }, EscrowOp.close, Except.ok ({ openFlag := false, actionNonce := 2, remaining := 0, out := 1000, paid := 250, recommitted := 300, actionDebits := 150, forfeited := 300 }, true)),
  ({ openFlag := false, actionNonce := 2, remaining := 0, out := 1000, paid := 250, recommitted := 300, actionDebits := 150, forfeited := 300 }, EscrowOp.pay 1, Except.error EscrowError.closed),
  ({ openFlag := true, actionNonce := 18446744073709551615, remaining := 500, out := 500, paid := 0, recommitted := 0, actionDebits := 0, forfeited := 0 }, EscrowOp.debit 10, Except.error EscrowError.nonce),
  ({ openFlag := true, actionNonce := 18446744073709551615, remaining := 500, out := 500, paid := 0, recommitted := 0, actionDebits := 0, forfeited := 0 }, EscrowOp.pay 500, Except.ok ({ openFlag := false, actionNonce := 18446744073709551615, remaining := 0, out := 500, paid := 500, recommitted := 0, actionDebits := 0, forfeited := 0 }, true)),
  ({ openFlag := false, actionNonce := 18446744073709551615, remaining := 0, out := 500, paid := 500, recommitted := 0, actionDebits := 0, forfeited := 0 }, EscrowOp.close, Except.error EscrowError.closed)
]

end Ghost.CodeProofs.Observed
