import FlowObserved

namespace Ghost.VMFlow

-- Reduce complete parent and child traces in a separate process so
-- the next kernel check can release these temporary expressions.
set_option maxHeartbeats 2500000 in
theorem compiledValueCalls : observedValueCalls.all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledContextCalls : observedContextCalls.all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledPayments : observedPayments.all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledReturnData : observedReturnData.all check := by decide +kernel

set_option maxHeartbeats 2500000 in
theorem compiledCallerExits : observedCallerExits.all check := by decide +kernel

end Ghost.VMFlow

#print axioms Ghost.VMFlow.compiledValueCalls
#print axioms Ghost.VMFlow.compiledContextCalls
#print axioms Ghost.VMFlow.compiledPayments
#print axioms Ghost.VMFlow.compiledReturnData
#print axioms Ghost.VMFlow.compiledCallerExits
