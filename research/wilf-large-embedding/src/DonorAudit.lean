import WilfLargeEmbedding
import AcceptedDonor
import Lean

/-! Independent review of the frozen Wilf proof. -/

namespace DonorAudit

open Lean Elab Command

private partial def closure (env : Environment) (todo : List Name) (seen : NameSet) :
    Except Name NameSet := do
  match todo with
  | [] => return seen
  | n :: tail =>
    if seen.contains n then return ← closure env tail seen
    let some ci := env.find? n | throw n
    return ← closure env (ci.getUsedConstantsAsSet.toList ++ tail) (seen.insert n)

private def renameLocals (fromPrefix toPrefix : Name) (e : Expr) : Expr :=
  e.replace fun expr => match expr with
    | .const n us => if fromPrefix.isPrefixOf n then some (.const (n.replacePrefix fromPrefix toPrefix) us) else none
    | _ => none

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let before := mkPrivateNameCore `AcceptedDonor `WilfProof
  let after := mkPrivateNameCore `WilfLargeEmbedding `WilfLargeEmbedding.PeakCounting
  let start := Name.str before "count_peaks"
  let finish := Name.str after "count_peaks"
  let .ok reached := closure env [start] {} | throwError "Incomplete donor closure"
  let .ok copied := closure env [finish] {} | throwError "Incomplete copy closure"
  let localNames := reached.toArray.filter before.isPrefixOf
  let common := reached.toArray.filter fun n => !before.isPrefixOf n
  let actual := copied.toArray.filter fun n => !after.isPrefixOf n
  unless common.qsort Name.lt == actual.qsort Name.lt do throwError "Imported names differ"
  unless localNames.size == (copied.toArray.filter after.isPrefixOf).size do throwError "Local count differs"
  for originalName in localNames.qsort Name.lt do
    let newName := originalName.replacePrefix before after
    unless copied.contains newName do throwError "Missing copied constant {newName}"
    let some left := env.find? originalName | throwError "Missing original {originalName}"
    let some right := env.find? newName | throwError "Missing copy {newName}"
    let some term := left.value? (allowOpaque := true) | throwError "Hidden body {originalName}"
    let some copiedTerm := right.value? (allowOpaque := true) | throwError "Hidden body {newName}"
    unless renameLocals before after left.type == right.type do throwError "Type differs at {newName}"
    unless renameLocals before after term == copiedTerm do throwError "Proof term differs at {newName}"
    logInfo m!"MATCHED_TYPE_AND_BODY {privateToUserName newName}"
  for suffix in ["peak", "count_peaks"] do
    let leftAx ← collectAxioms (Name.str before suffix)
    let rightAx ← collectAxioms (Name.str after suffix)
    let expected := if suffix == "peak" then #[`propext] else #[`propext, `Classical.choice, `Quot.sound]
    unless leftAx.qsort Name.lt == expected.qsort Name.lt && rightAx.qsort Name.lt == expected.qsort Name.lt do
      throwError "Unexpected axioms at {suffix}"
    logInfo m!"DONOR_AND_COPY_AXIOMS {suffix} {leftAx}"
  for n in common do
    if n == `sorryAx || (`WilfProof).isPrefixOf (privateToUserName n) ||
        n == `WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture ||
        n == `WilfNumericalSemigroupConjecture.wilf_conjecture_embedding_dim_le_three then
      throwError "Unexpected dependency {n}"
  let commonNames := common.map (·.toString) |>.qsort (· < ·)
  liftIO <| IO.FS.writeFile "audits/peak-imports.txt" (String.intercalate "\n" commonNames.toList)
  logInfo m!"PEAK_CLOSURES_EQUAL locals={localNames.size} imports={common.size}"

end DonorAudit
