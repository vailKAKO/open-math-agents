import SaturatedConsumer

/-! Check the elaborated fiber, saturation, and corollary proofs at both actual native consumers. -/

namespace FugledeSaturationDependencyReview
open Lean
private def moduleOf (env : Environment) (decl : Name) : Name :=
  (env.getModuleIdxFor? decl).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD .anonymous


private def auditedModule (name : Name) : Bool :=
  [`FugledePrimePower, `ModularFourier, `TwoPrimePowerAlgebra, `TwoPrimePowerFuglede, `FugledeAudit.PaperStatements, `FugledeAudit.FiniteFourierBasics, `FiberTiling, `SaturatedFuglede, `SaturatedConsumer].contains name

private partial def reachable (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | k :: rest =>
    if seen.contains k then reachable env rest seen
    else if auditedModule (moduleOf env k) then
      match env.checked.get.find? k with
      | none => panic! "unresolvable checked local constant"
      | some ci => reachable env (ci.getUsedConstantsAsSet.toList ++ rest) (seen.insert k)
    else reachable env rest (seen.insert k)

private def inspect (env : Environment) (root : Name) (required : List Name) (excluded : List Name := []) :
    Elab.Command.CommandElabM Unit := do
  let graph := reachable env [root]
  for k in required do
    unless graph.contains k do throwError "absent required dependency {k} in {root}"
  for k in ([`sorryAx] ++ excluded) do
    if graph.contains k then throwError "unexpected dependency {k} in {root}"
  let mut counts : NameMap Nat := {}
  for k in graph do
    if (`OMA).isPrefixOf k || (`Fuglede).isPrefixOf k then
      throwError "unexpected catalogue dependency {k} in {root}"
    let m := moduleOf env k
    if auditedModule m then
      if let some (.axiomInfo _) := env.checked.get.find? k then throwError "local axiom {k}"
      counts := counts.insert m ((counts.find? m).getD 0 + 1)
      logInfo m!"CONST {root} {m} {k}"
  for (m, count) in counts do
    logInfo m!"MODULE {root} {m} {count}"

run_cmd
  let env := (← getEnv).setExporting false
  let swap := `FugledeSaturation.swap_orthogonal
  let srcSwap := `FugledeAudit.spectral_pair_swap
  let order := `FugledeSaturation.order_of_same_fiber_difference
  let fibers := `FugledeSaturation.common_fiber_spectra
  let lift := `FugledeFibers.lift_fiber_tilings
  let common := `FugledeSaturation.common_saturated_complement
  let old := `FugledeTwoPrimePower.common_complement
  let both := `FugledeSaturationConsumer.commonAt_primePow_mul_prime
  let pp := `FugledePrimePower.exists_complement_primePow
  inspect env swap [srcSwap,`FugledeAudit.spectral_pair_column_gram,`FugledePrimePower.literalPhase_eq_stdAddChar]
  inspect env fibers [swap,order,`FugledeFibers.card_eq_sum_fibers,`FugledePrimePower.exists_digit_mask,
    `FugledePrimePower.order_position,`FugledePrimePower.cyclotomic_dvd_mask_iff,
    `FugledePrimePower.card_le_of_character_orthogonality,`FugledePrimePower.card_dvd_of_cyclotomic,
    `Nat.Coprime.mul_dvd_of_dvd_of_dvd,`Finset.sum_eq_sum_iff_of_le] [old,pp]
  inspect env common [fibers,lift,pp,`FugledeFibers.mem_liftComplement] [old]
  inspect env `FugledeSaturationConsumer.native_H2_saturated [common,fibers,lift,pp] [old]
  inspect env `FugledeSaturationConsumer.native_H1_saturated [common,fibers,lift,pp] [old]
  inspect env both [common,old,srcSwap,`FugledeModularFourier.bijective_add_of_fourier]
  inspect env `FugledeSaturationConsumer.native_H2_primePow_mul_prime [both,common,old]
  inspect env `FugledeSaturationConsumer.native_H1_primePow_mul_prime [both,common,old,`FugledePrimePower.individual_of_common]

end FugledeSaturationDependencyReview
