import NativeControls
import Lean

/-! Audit every kernel declaration of the proof, consumers and merged reducer. -/

open Lean

namespace HyperbolicSparseInventory

set_option maxHeartbeats 0 in
run_cmd do
  let e := (← getEnv).setExporting false
  let owner := fun (n : Name) =>
    (e.getModuleIdxFor? n).map (fun i => e.header.moduleNames[i.toNat]!) |>.getD .anonymous
  let modules := [
      `FormalConjectures.Other.HyperbolicGroupsResiduallyFinite,
      `OMAReductions.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R2,
      `WeakPrefix,
      `CyclicConjugacy,
      `SparsePresentation,
      `SplitRelators,
      `SparseSmallCancellation,
      `SparseControls,
      `NativeControls]
  let project := fun (n : Name) => modules.contains n
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let catalog := [
      `HyperbolicGroupsResiduallyFinite.hyperbolic_residuallyFinite,
      `HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top,
      `HyperbolicGroupsResiduallyFinite.hyperbolic_residuallyFinite_iff_exists_finiteIndex_ne_top]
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
    (`SparsePresentation.factorMaps_universal, [
      `SparsePresentation.relationSubgroup,
      `SparsePresentation.factorMap,
      `SparsePresentation.relator]),
    (`SparsePresentation.registered_implies_canonical_injectivity, [
      `OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R2.H2,
      `SparsePresentation.factorMaps_universal]),
    (`SparseSmallCancellation.symmetrized_eq_splitRelatorSet, [
      `WeakPrefix.mem_of_weaklyCyclicallyReduced_conjugate,
      `SplitRelators.splitRelatorSet_conjugate,
      `SplitRelators.conjugate_at_end_mem_splitRelatorSet]),
    (`SparseSmallCancellation.piece_length_le_two, [
      `SparseSmallCancellation.symmetrized_eq_splitRelatorSet,
      `SplitRelators.splitWord_eq_of_take_two,
      `SplitRelators.consecutive_tags_rigid,
      `WeakPrefix.take_two_mul_of_weaklyReduced]),
    (`SparseSmallCancellation.sparse_relators_satisfy_CPrimeOneSixth, [
      `SparseSmallCancellation.piece_length_le_two,
      `SparseSmallCancellation.symmetrized_length_ge_32]),
    (`SparseSmallCancellation.symmetrized_normalClosure, [
      `SparseSmallCancellation.symmetrized_eq_splitRelatorSet,
      `SplitRelators.splitRelatorSet_normalClosure]),
    (`HyperbolicSparseReview.native_step, [
      `SparseSmallCancellation.GeometricInput,
      `SparseSmallCancellation.sparse_relators_satisfy_CPrimeOneSixth,
      `SparsePresentation.registered_from_canonical,
      `OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R2.H2]),
    (`HyperbolicSparseReview.native_parent, [
      `HyperbolicSparseReview.native_step,
      `OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R2.main,
      `OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R2.H1]),
    (`SparseControls.duplicated_tags_without_meet, [
      `SparsePresentation.repeated_tail_forces_collision]),
    (`HyperbolicSparseReview.empty_relations_injective, [
      `SparsePresentation.canonical_injective_of_relations])]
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
    if n != `HyperbolicSparseReview.native_step && n != `HyperbolicSparseReview.native_parent then
      if reach.contains `SparseSmallCancellation.GeometricInput then throwError "geometric premise leaked into {n}"
    unless required.all (fun d => reach.contains d) do throwError "missing route {n}"
    let projectNames := (reach.toArray.qsort Name.lt).filter (fun d => project (owner d))
    logInfo m!"ROUTE {(Json.mkObj [("root", toJson n.toString), ("closure", toJson (projectNames.map Name.toString))]).compress}"

end HyperbolicSparseInventory
