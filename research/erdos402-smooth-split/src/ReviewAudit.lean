import NativeControls
import Lean

/-! Audit every kernel declaration of the proof, consumers and merged reducer. -/

open Lean

namespace Erdos402ReviewInventory

set_option maxHeartbeats 0 in
run_cmd do
  let e := (← getEnv).setExporting false
  let owner := fun (n : Name) =>
    (e.getModuleIdxFor? n).map (fun i => e.header.moduleNames[i.toNat]!) |>.getD .anonymous
  let project := fun (n : Name) =>
    [`Counterexamples, `NativeControls, `OMAReductions.R_Erdos402_erdos_402_R1_H2_R1, `OMAReductions.R_Erdos402_erdos_402_R1,
      `FormalConjectures.ErdosProblems.«402»].contains n
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let catalog := [`Erdos402.erdos_402, `Erdos402.erdos_402.variants.equality,
    `Erdos402.erdos_402.variants.szegedy_zaharescu_weak]
  for mod in [`FormalConjectures.ErdosProblems.«402», `OMAReductions.R_Erdos402_erdos_402_R1,
      `OMAReductions.R_Erdos402_erdos_402_R1_H2_R1, `Counterexamples, `NativeControls] do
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
    (`OMA.Erdos402SmoothAudit.diagonal_false, [`OMA.R_Erdos402_erdos_402_R1_H2_R1.H1,
      `OMA.Erdos402SmoothAudit.diagonal_iff_card_one, `OMA.R_Erdos402_erdos_402_R1.Glue.pos_of_mem]),
    (`OMA.Erdos402SmoothAudit.distinct_false, [`OMA.R_Erdos402_erdos_402_R1_H2_R1.H2]),
    (`Erdos402Review.original_at_one, [`OMA.Erdos402SmoothAudit.one_witness]),
    (`Erdos402Review.original_at_five, [`OMA.Erdos402SmoothAudit.powersOfTwo_witness]),
    (`OMA.Erdos402SmoothAudit.parent_iff_nontrivialDistinct, [`OMA.R_Erdos402_erdos_402_R1.H2,
      `OMA.Erdos402SmoothAudit.NontrivialDistinct, `OMA.Erdos402SmoothAudit.diagonal_iff_card_one,
      `OMA.R_Erdos402_erdos_402_R1.Glue.card_one]),
    (`Erdos402Review.least_nonsingleton_size, [`OMA.Erdos402SmoothAudit.eq_singleton_of_card_le_four]),
    (`Erdos402Review.original_from_repaired, [`OMA.R_Erdos402_erdos_402_R1.main,
      `OMA.R_Erdos402_erdos_402_R1.H1, `OMA.Erdos402SmoothAudit.NontrivialDistinct,
      `OMA.Erdos402SmoothAudit.parent_iff_nontrivialDistinct])]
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
    for d in catalog ++ [`sorryAx, `OMA.R_Erdos402_erdos_402_R1_H2_R1.main] do
      if reach.contains d then throwError "invalid source dependence {n} {d}"
    unless required.all (fun d => reach.contains d) do throwError "missing route {n}"
    let projectNames := (reach.toArray.qsort Name.lt).filter (fun d => project (owner d))
    logInfo m!"ROUTE {(Json.mkObj [("root", toJson n.toString), ("closure", toJson (projectNames.map Name.toString))]).compress}"

end Erdos402ReviewInventory
