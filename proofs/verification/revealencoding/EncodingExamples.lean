import ObservedEncoding

namespace Ghost.RevealEncoding.Fixture

set_option maxHeartbeats 3000000 in
theorem compiledRows : observations = expectedRows := by decide

#print axioms compiledRows

end Ghost.RevealEncoding.Fixture
