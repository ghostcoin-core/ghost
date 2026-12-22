import ConfirmationCases
import PreparedHeaders
open Ghost.Witness
def event : Ghost.Best.Event := ⟨[100],101⟩
def admitNow (p : Pair) (first last now : Nat) (n := 1) (keep := true) :=
  canAsk saved (handOver saved [100] [event] n keep) report p
    (fun h => 120 + h % 100 * 10) 10 first last now
def different : Source := ⟨2,some chainId,some ⟨101,102,100,true⟩,none,none⟩
example : admitNow pair 158 160 160 = true := by decide
example : admitNow pair 158 160 160 0 false = true := by decide
example : warmCount 63 = 63 ∧ warmCount 67 = 64 ∧ warmCount 1024 = 0 := by decide
