import AppliedDiagnostic
import ReviewKernel

/-! Check each link from native reflexivity to the frozen source placeholder. -/

set_option maxHeartbeats 0 in
run_cmd ReviewKernel.diagnostic "../../evidence/diagnostic-walks.json"
