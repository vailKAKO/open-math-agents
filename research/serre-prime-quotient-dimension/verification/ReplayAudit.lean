import ConsumerAudit
import Lean

/-! Audit the new local declarations and test the finite-length boundary. -/

open IsLocalRing Lean

namespace SerreReplay

theorem radical_without_finite_length_fails :
    ((⊥ : Ideal (PowerSeries ℚ)) ⊔ ⊥).radical ≠ maximalIdeal (PowerSeries ℚ) := by
  have hp : (⊥ : Ideal (PowerSeries ℚ)).IsPrime := Ideal.isPrime_bot
  rw [sup_bot_eq, hp.radical]
  intro h
  have hx := OMA.H2Proof.z4 (A := ℚ)
  rw [← h, Ideal.mem_bot] at hx
  exact PowerSeries.X_ne_zero hx

end SerreReplay

#print axioms SerreReplay.radical_without_finite_length_fails

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for moduleName in [`SerreBridge, `SerreDimExact, `ConsumerAudit] do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing local module {moduleName}"
    for name in env.header.moduleData[idx.toNat]!.constNames do
      let some info := env.checked.get.find? name | throwError "Missing kernel declaration {name}"
      if let .axiomInfo _ := info then throwError "Local axiom {name}"
      let axioms ← collectAxioms name
      unless axioms.all (fun ax => allowed.contains ax) do throwError "{name} uses {axioms}"
      logInfo m!"SERRE_DECL {moduleName} {name} {axioms}"
  let original ← collectAxioms ``SerreMultiplicityConjectures.intersectionMultiplicity_nonneg
  unless original.contains ``sorryAx do throwError "Missing original-placeholder control"
  logInfo "SERRE_CONTROL native_nonnegativity_placeholder sorryAx"
