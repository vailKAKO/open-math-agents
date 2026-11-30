import ReviewConsumers
import Lean

/-! Enumerate the frozen rank engine and all three control/consumer modules, including
private and generated constants. Catalogue placeholder dependence is probed separately. -/

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let e := (← getEnv).setExporting false
  let mods := [`Max160Ranks, `BoundaryControls, `PositiveControl, `ReviewConsumers]
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  for mod in mods do
    let some idx := e.getModuleIdx? mod | throwError "missing {mod}"
    let md := e.header.moduleData[idx.toNat]!
    unless md.constNames.size == md.constants.size do throwError "incomplete {mod}"
    for n in md.constNames do
      let some c := e.checked.get.find? n | throwError "missing {n}"
      if c.isUnsafe then throwError "unsafe {n}"
      let axs := (← collectAxioms n).qsort Name.lt
      unless axs.all allowed.contains do throwError "unexpected axioms in {n}: {axs}"
      let kind := match c with
        | .defnInfo _ => "definition"
        | .thmInfo _ => "theorem"
        | .opaqueInfo _ => "opaque"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
        | .quotInfo _ => "quotient"
        | .axiomInfo _ => "axiom"
      if kind == "axiom" then throwError "new axiom {n}"
      logInfo m!"KERNEL {mod} {kind} {n} {axs}"
    for n in md.extraConstNames do
      unless (e.checked.get.find? n).isSome == md.constNames.contains n do
        throwError "unaccounted compiler name {n}"
    logInfo m!"COUNT {mod} {md.constNames.size} {md.extraConstNames.size}"
  let native := `OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1.main
  let residual := `OMA.Max160Ranks.RankedRemainder
  let routes := [
    (`OMA.Max160Ranks.collision_of_rank_failure, [`OMA.Max160Ranks.classify_native, `OMA.Max160Ranks.checkStrong_sound,
        `OMA.Max160Ranks.checkTuple_sound, `OMA.Max160Ranks.fixed_tail_bounds, `OMA.Max160Ranks.validRows2,
        `OMA.Max160Ranks.validRows3, `OMA.Max160Ranks.validRows4, `OMA.Max160Ranks.validRows5], false),
    (`RankReview.lowSecond_collision, [`OMA.Max160Ranks.collision_of_rank_failure], false),
    (`RankReview.literal, [`OMA.Max160Ranks.native_of_ranked_remainder], true),
    (`RankReview.parent, [native, `OMA.Max160Ranks.native_of_ranked_remainder], true)]
  for (root, needed, conditional) in routes do
    let mut visited : NameSet := {}
    let mut todo := [root]
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      unless visited.contains n do
        visited := visited.insert n
        if let some idx := e.getModuleIdxFor? n then
          if mods.contains e.header.moduleNames[idx.toNat]! || n == native then
            let some c := e.checked.get.find? n | throwError "missing route {n}"
            todo := c.getUsedConstantsAsSet.toList ++ todo
    unless needed.all visited.contains && visited.contains residual == conditional do
      throwError "invalid route for {root}"
    logInfo m!"ROUTE {root}"
  let c := `Erdos1.erdos_1.variants.least_N_9
  unless (← collectAxioms c).contains `sorryAx do throwError "missing catalogue positive control"
  logInfo m!"PLACEHOLDER {c}"

#print axioms OMA.Max160Ranks.fixedPairFloor
#print axioms OMA.Max160Ranks.checkTuple_sound
#print axioms OMA.Max160Ranks.levelSeven_sound
#print axioms OMA.Max160Ranks.levelSix_sound
#print axioms OMA.Max160Ranks.sevenCut
#print axioms OMA.Max160Ranks.sixCut
#print axioms OMA.Max160Ranks.tailSix
#print axioms OMA.Max160Ranks.tailSeven
#print axioms OMA.Max160Ranks.checkedNext_sound
#print axioms OMA.Max160Ranks.fixedPairFloorStrong
#print axioms OMA.Max160Ranks.checkStrong_sound
#print axioms OMA.Max160Ranks.tailBound2
#print axioms OMA.Max160Ranks.tailBound3
#print axioms OMA.Max160Ranks.tailBound3GapTwo
#print axioms OMA.Max160Ranks.tailBound4
#print axioms OMA.Max160Ranks.tailBound4GapTwo
#print axioms OMA.Max160Ranks.tailBound5
#print axioms OMA.Max160Ranks.tailBound5GapTwo
#print axioms OMA.Max160Ranks.largeTail
#print axioms OMA.Max160Ranks.collision_of_small_tail
#print axioms OMA.Max160Ranks.consumer
#print axioms OMA.Max160Ranks.fixed_tail_bounds
#print axioms OMA.Max160Ranks.classify_native
#print axioms OMA.Max160Ranks.collision_of_rank_failure
#print axioms OMA.Max160Ranks.native_of_ranked_remainder

#print axioms RankReview.literal
#print axioms RankReview.parent
#print axioms RankReview.lowSecond_native
#print axioms RankReview.lowSecond_collision
