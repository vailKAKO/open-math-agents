import RegisteredConsumer

/-! Check the elaborated proof graph through the prime-power bridge, modular constants and both actual consumers. -/

namespace FugledeTwoPrimeDependencyReview
open Lean
private def moduleOf (env : Environment) (decl : Name) : Name :=
  (env.getModuleIdxFor? decl).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD .anonymous


private def auditedModule (name : Name) : Bool :=
  [`FugledePrimePower, `ModularFourier, `TwoPrimePowerAlgebra, `TwoPrimePowerFuglede, `RegisteredConsumer].contains name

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

private def inspect (env : Environment) (root : Name) (required : List Name) :
    Elab.Command.CommandElabM Unit := do
  let graph := reachable env [root]
  for k in required do
    unless graph.contains k do throwError "absent required dependency {k} in {root}"
  for k in [`sorryAx, `FugledePrimePower.exists_complement_primePow, `FugledePrimePower.commonAt_primePow,
      `FugledePrimePower.individualAt_primePow] do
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
  let crt := `FugledeTwoPrimePower.order_eq_left_mul_primePow
  let div := `FugledeTwoPrimePower.cyclotomic_projection_divisor
  let proj := `FugledeTwoPrimePower.injective_spectrum_projection
  let eval := `FugledeTwoPrimePower.eval_mask_eq_projected_sum
  let χ := `FugledeModularFourier.exists_injective_character
  let fourier := `FugledeModularFourier.bijective_add_of_fourier
  let sat := `FugledeTwoPrimePower.common_quotient_bijection
  let common := `FugledeTwoPrimePower.common_complement
  inspect env div [`Polynomial.cyclotomic_mul_prime_pow_eq]
  inspect env proj [crt,`FugledePrimePower.card_dvd_of_cyclotomic,`FugledePrimePower.literalPhase_eq_stdAddChar]
  inspect env fourier [`AddChar.sum_mulShift,`Fintype.bijective_iff_surjective_and_card]
  inspect env sat [proj,crt,div,eval,χ,fourier,`FugledeModularFourier.isPrimitiveRoot_apply,
    `FugledePrimePower.exists_digit_mask,`FugledePrimePower.cyclotomic_dvd_mask_iff,
    `FugledePrimePower.card_le_of_character_orthogonality]
  inspect env common [sat]
  inspect env `FugledeTwoPrimePowerConsumer.native_H2_twoPrimePowers [common]
  inspect env `FugledeTwoPrimePowerConsumer.native_H1_twoPrimePowers [common]

end FugledeTwoPrimeDependencyReview
