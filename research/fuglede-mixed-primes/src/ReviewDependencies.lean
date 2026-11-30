import MixedPrimeFuglede

/-! Traverse the elaborated proof graph through the donor, prime-power base and present mixed proof. -/

namespace FugledeMixedRootAudit
open Lean

private def modName (env : Environment) (k : Name) : Name :=
  (env.getModuleIdxFor? k).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD .anonymous

private def tracked (m : Name) : Bool :=
  (`FugledeAudit).isPrefixOf m || m == `FugledePrimePower || m == `MixedPrimeFuglede

private partial def closure (env : Environment) (pending : List Name) (seen : NameSet := {}) : NameSet :=
  match pending with
  | [] => seen
  | k :: ks =>
    if seen.contains k then closure env ks seen
    else if tracked (modName env k) then
      match env.checked.get.find? k with
      | none => panic! "missing checked dependency"
      | some ci => closure env (ci.getUsedConstantsAsSet.toList ++ ks) (seen.insert k)
    else closure env ks (seen.insert k)

private def requirements (env : Environment) (proof : Name) (roots : List Name) : Elab.Command.CommandElabM Unit := do
  let all := closure env [proof]
  for k in roots do
    unless all.contains k do throwError "missing {k} from {proof}"
  for k in all do
    let m := modName env k
    if tracked m then
      if let some (.axiomInfo _) := env.checked.get.find? k then throwError "local axiom {k}"
      logInfo m!"REACH {proof} {m} {k}"
    if k == `sorryAx || (`OMA).isPrefixOf k || (`Fuglede).isPrefixOf k then
      throwError "unexpected research placeholder or catalogue dependency {k}"

run_cmd
  let env := (← getEnv).setExporting false
  let donor := `FugledeAudit.automatic_prime_step_descent
  let lift := `FugledeAudit.quotient_lifts_exact_tiling
  let base := `FugledePrimePower.exists_complement_primePow
  let step := `FugledeMixedPrime.uniformComplement_mul_odd_prime
  let iter := `FugledeMixedPrime.uniformComplement_mixedPrimes
  requirements env donor [`FugledeAudit.spectral_pair_literal_projection_zero,
    `FugledeAudit.spectral_pair_frequency_projection_injective,`FugledeAudit.spectral_pair_physical_projection_injective,
    `FugledeAudit.spectral_pair_reduction_is_spectral,lift]
  requirements env step [donor,lift,`FugledeMixedPrime.spectralPair_matches]
  requirements env iter [step,base]
  requirements env `FugledeMixedPrime.commonFamily_mixedPrimes [iter]
  requirements env `FugledeMixedPrime.individual_mixedPrimes [iter]
  for k in [`FugledeAudit.automatic_prime_step_descent,`FugledeMixedPrime.uniformComplement_mixedPrimes] do
    let reachable := closure env [k]
    if reachable.contains `FugledeAudit.squareFreeMainStatement ||
        reachable.contains `FugledeAudit.squareFreeEquivalenceStatement then
      throwError "unexpected squarefree global result in {k}"

#print axioms FugledeAudit.automatic_prime_step_descent
#print axioms FugledeAudit.quotient_lifts_exact_tiling
#print axioms FugledeMixedPrime.uniformComplement_mixedPrimes
#print axioms FugledeMixedPrime.commonFamily_mixedPrimes
#print axioms FugledeMixedPrime.individual_mixedPrimes
end FugledeMixedRootAudit
