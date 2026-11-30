import FugledePrimePower

/-! Traverse the checked expressions of the assembled module, including generated constants and boundary references. -/

namespace FugledeRootDependencies
open Lean

private partial def footprint (env : Environment) (m : ModuleIdx)
    (pending : List Name) (seen : NameSet := {}) : NameSet :=
  match pending with
  | [] => seen
  | k :: ks =>
    if seen.contains k then footprint env m ks seen
    else if env.getModuleIdxFor? k == some m then
      match env.checked.get.find? k with
      | none => panic! "unavailable checked declaration"
      | some info => footprint env m (info.getUsedConstantsAsSet.toList ++ ks) (seen.insert k)
    else footprint env m ks (seen.insert k)

run_cmd
  let env := (← getEnv).setExporting false
  let some m := env.getModuleIdx? `FugledePrimePower | throwError "missing proof module"
  if env.contains `OMAFugledeT1.mask || env.contains `OMA.solution then
    throwError "unexpected preproved donor or submission theorem"
  let key := `FugledePrimePower.exists_complement_primePow
  let coverage := footprint env m [key]
  for k in [`FugledePrimePower.primitive_stdAddChar_at, `FugledePrimePower.aeval_mask_stdAddChar,
      `FugledePrimePower.cyclotomic_dvd_mask_iff,`FugledePrimePower.order_position,
      `FugledePrimePower.card_dvd_of_cyclotomic,`FugledePrimePower.exists_digit_mask,
      `FugledePrimePower.tiles_of_character_products,`FugledePrimePower.card_le_of_character_orthogonality,
      `FugledePrimePower.literalPhase_eq_stdAddChar,`FugledePrimePower.mask_dvd_of_position] do
    unless coverage.contains k do throwError "missing mathematical dependency {k}"
  for k in coverage do
    if env.getModuleIdxFor? k == some m then logInfo m!"LOCAL {privateToUserName k}"
    if k.toString.startsWith "OMA." || k.toString.startsWith "OMAFugledeT1." ||
        k.toString.startsWith "Fuglede." || k == `sorryAx then
      throwError "unexpected catalogue, donor or placeholder dependency {k}"
  for k in [`FugledePrimePower.commonAt_primePow,`FugledePrimePower.individualAt_primePow] do
    unless (footprint env m [k]).contains key do throwError "missing principal theorem in {k}"
  for (k,c) in [(`FugledePrimePower.common_registration,`OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H2),
      (`FugledePrimePower.individual_registration,`OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1.H1)] do
    unless (footprint env m [k]).contains c do throwError "missing actual registered definition in {k}"
    logInfo m!"REGISTERED {k} uses {c}"
end FugledeRootDependencies
