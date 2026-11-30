import ReviewConsumers
import Lean

/-! Audit kernel declarations in the original, reduction chain, four frozen modules and native consumers. -/

open Lean

namespace Erdos1162Inventory

set_option maxHeartbeats 0 in
run_cmd do
  let e := (← getEnv).setExporting false
  let owner := fun (n : Name) =>
    (e.getModuleIdxFor? n).map (fun i => e.header.moduleNames[i.toNat]!) |>.getD .anonymous
  let modules := [
      `FormalConjectures.ErdosProblems.«1162»,
      `OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1,
      `OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2,
      `OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H2_R1,
      `OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H2_R1_H1_R1,
      `Unit19GeneratorBounds,
      `PrimitiveAffine,
      `NativeConsumer,
      `PrimitiveControls,
      `ReviewConsumers]
  let project := fun (n : Name) => modules.contains n
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let catalog := [
      `Erdos1162.erdos_1162,
      `Erdos1162.erdos_1162.answer,
      `Erdos1162.erdos_1162.variants.pyber,
      `Erdos1162.erdos_1162.variants.roney_dougal_tracey,
      `Erdos1162.erdos_1162.variants.roney_dougal_tracey_bounds]
  for mod in modules do
    let some i := e.getModuleIdx? mod | throwError "missing imported module {mod}"
    let md := e.header.moduleData[i.toNat]!
    unless md.constNames.size == md.constants.size do throwError "incomplete inventory {mod}"
    for n in md.constNames do
      let some c := e.checked.get.find? n | throwError "missing kernel constant {n}"
      if c.isUnsafe then throwError "unsafe constant {n}"
      unless c.isTheorem || c.isDefinition do throwError "unexpected declaration kind {n}"
      let ax := (← collectAxioms n).qsort Name.lt
      let positive := catalog.contains n
      unless ax.all (fun x => allowed.contains x || (positive && x == `sorryAx)) &&
          ax.contains `sorryAx == positive do throwError "unauthorized axiom {n} {ax}"
      let ds := c.getUsedConstantsAsSet.toArray.qsort Name.lt
      for d in ds do
        if md.extraConstNames.contains d && !md.constNames.contains d then
          throwError "kernel expression references compiler-only name {d}"
      let row := Json.mkObj [("module", toJson mod.toString), ("name", toJson n.toString),
        ("kind", toJson (if c.isTheorem then "theorem" else "definition")),
        ("axioms", toJson (ax.map Name.toString)), ("catalogue_placeholder", toJson positive),
        ("project_dependencies", toJson ((ds.filter (fun d => project (owner d))).map Name.toString))]
      logInfo m!"DECL {row.compress}"
    for n in md.extraConstNames do
      let hasKernel := (e.checked.get.find? n).isSome
      unless hasKernel == md.constNames.contains n do throwError "unaccounted kernel name {n}"
      logInfo m!"CODEGEN {mod} {n} {hasKernel}"
    logInfo m!"COUNT {mod} {md.constNames.size} {md.extraConstNames.size}"
  let routes := [
    (`Unit19PrimitiveAffine.exists_affine_coordinates, [`Unit19PrimitiveAffine.regular_prime_exponent]),
    (`Unit19PrimitiveAffine.card_le_pow_log, [`Unit19PrimitiveAffine.card_le_pow_of_affine, `Unit19PrimitiveAffine.exists_affine_coordinates]),
    (`Unit19PrimitiveAffine.common_affine_container, [`Unit19PrimitiveAffine.exists_affine_coordinates, `Unit19PrimitiveAffine.affinePermutations, `Unit19PrimitiveAffine.card_affinePermutations_le]),
    (`Unit19GeneratorBounds.two_pow_rank_le_card, [`Unit19GeneratorBounds.exists_generators]),
    (`Unit19Native.large_primitive_rank, [`Unit19Native.primitive_order, `Unit19GeneratorBounds.exists_rank_threshold]),
    (`Unit19Native.large_primitive_orbit_rank, [`Unit19PrimitiveAffine.card_le_pow_log, `Unit19GeneratorBounds.two_pow_rank_le_card, `Unit19Native.orbitImage]),
    (`Erdos1162Review.rank_zero_on_fixed_orbits, [`Unit19Native.large_primitive_orbit_rank]),
    (`Unit19PrimitiveControls.cyclic_four_not_primitive, [`Unit19PrimitiveAffine.regular_prime_exponent]),
    (`Erdos1162Review.native_parent, [`Erdos1162Review.registered_type, `OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H2_R1_H1_R1.H1, `OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H2_R1_H1_R1.H2, `OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H2_R1_H1_R1.H3, `OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H2_R1_H1_R1.main])]
  for (n, required) in routes do
    let mut reach : NameSet := {}
    let mut stack := [n]
    while !stack.isEmpty do
      let d := stack.head!
      stack := stack.tail!
      unless reach.contains d do
        reach := reach.insert d
        if project (owner d) then
          let some c := e.checked.get.find? d | throwError "missing constant {d}"
          stack := c.getUsedConstantsAsSet.toList ++ stack
    for d in catalog ++ [`sorryAx] do
      if reach.contains d then throwError "invalid source dependence {n} {d}"
    if n != `Erdos1162Review.native_parent && reach.contains `OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H2_R1_H1_R1.H2 then
      throwError "registered counting premise leaked into bounded theorem {n}"
    unless required.all (fun d => reach.contains d) do throwError "missing route {n}"
    let projectNames := (reach.toArray.qsort Name.lt).filter (fun d => project (owner d))
    logInfo m!"ROUTE {(Json.mkObj [("root", toJson n.toString), ("closure", toJson (projectNames.map Name.toString))]).compress}"

end Erdos1162Inventory
