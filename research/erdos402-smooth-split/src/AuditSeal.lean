import ReviewAudit
import Lean

/-! Verify that the declaration audit introduced no kernel constants of its own. -/

open Lean

run_cmd do
  let env := (← getEnv).setExporting false
  let some idx := env.getModuleIdx? `ReviewAudit | throwError "auditor unavailable"
  let md := env.header.moduleData[idx.toNat]!
  unless md.constNames.isEmpty && md.constants.isEmpty do throwError "auditor introduced a declaration"
  logInfo m!"AUDITOR_EXPORTED_KERNEL_DECLARATIONS {md.constNames.size}"
