import NativeControls
import Lean

/-! Audit every kernel declaration of the proof, consumers and merged reducer. -/

open Lean

namespace Erdos120ReviewInventory

set_option maxHeartbeats 0 in
run_cmd do
  let e := (← getEnv).setExporting false
  let owner := fun (n : Name) =>
    (e.getModuleIdxFor? n).map (fun i => e.header.moduleNames[i.toNat]!) |>.getD .anonymous
  let project := fun (n : Name) =>
    [`Erdos120R3Obstruction, `Audit, `NativeControls, `OMAReductions.R_Erdos120_erdos_120_R3,
      `FormalConjectures.ErdosProblems.«120»].contains n
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let catalog := [`Erdos120.erdos_120, `Erdos120.erdos_120.variants.finite_set]
  for mod in [`FormalConjectures.ErdosProblems.«120», `OMAReductions.R_Erdos120_erdos_120_R3,
      `Erdos120R3Obstruction, `Audit, `NativeControls] do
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
    (`Erdos120R3Audit.exact_negation, [`OMA.R_Erdos120_erdos_120_R3.H2,
      `Erdos120R3Obstruction.bad_slopes_volume_le, `Erdos120R3Obstruction.exists_missed_dilation]),
    (`Erdos120Review.one_slope_for_all_samples, [`Erdos120R3Obstruction.exists_missed_dilation]),
    (`Erdos120R3Audit.original_scope, [`Erdos120.Erdos120For, `Erdos120R3Obstruction.original_of_unbounded]),
    (`Erdos120Review.parent_from_repair, [`Erdos120.Erdos120For, `Erdos120R3Obstruction.BoundedBlockers,
      `Erdos120R3Obstruction.original_of_unbounded])]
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
    for d in catalog ++ [`sorryAx, `OMA.R_Erdos120_erdos_120_R3.main] do
      if reach.contains d then throwError "invalid source dependence {n} {d}"
    unless required.all (fun d => reach.contains d) do throwError "missing route {n}"
    let projectNames := (reach.toArray.qsort Name.lt).filter (fun d => project (owner d))
    logInfo m!"ROUTE {(Json.mkObj [("root", toJson n.toString), ("closure", toJson (projectNames.map Name.toString))]).compress}"

end Erdos120ReviewInventory
