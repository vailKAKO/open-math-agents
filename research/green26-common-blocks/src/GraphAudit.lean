import Green26Structured

/-! Audit the generated proof declarations, transitive axioms and native Green 26 dependencies. -/

namespace Green26Graph
open Lean
private def origin (e : Environment) (n : Name) : Name :=
  (e.getModuleIdxFor? n).map (fun i => e.header.moduleNames[i.toNat]!) |>.getD .anonymous
private def project (n : Name) : Bool :=
  [`FormalConjectures.GreensOpenProblems.«26», `OMAReductions.R_Green26_green_26_variants_open_R1,
    `Green26AcceptedH3, `Green26Structured].contains n
private partial def walk (e : Environment) (queue : List Name) (seen : NameSet := {}) : NameSet :=
  match queue with
  | [] => seen
  | k::ks =>
    if seen.contains k then walk e ks seen else
      if project (origin e k) then
        match e.checked.get.find? k with
        | some ci => walk e (ci.getUsedConstantsAsSet.toList ++ ks) (seen.insert k)
        | none => panic! "missing project body"
      else walk e ks (seen.insert k)

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for moduleName in [`Green26Structured, `Green26AcceptedH3] do
    let some idx := env.getModuleIdx? moduleName | throwError "Missing actual module {moduleName}"
    let decls := env.header.moduleData[idx.toNat]!.constNames
    for n in decls do
      let axs ← collectAxioms n
      unless axs.all (fun a => allowed.contains a) do throwError "{n} uses {axs}"
      logInfo m!"G26_DECL {moduleName} {n} {axs}"
  let matrix := ``Green26BlockPermanent.exists_stacked_columns_of_common_blocks
  let cube := ``Green26BlockPermanent.sum_cubes_of_common_blocks
  let roots := [``Green26BlockPermanent.permanent_blockTriangular,
    ``Green26BlockPermanent.exists_one_column_per_basis, matrix, cube, ``OMA.solution]
  for root in roots do
    let seen := walk env [root]
    for n in seen do
      if n == ``sorryAx || (`Green26.green_26).isPrefixOf n || n == ``OMA.R_Green26_green_26_variants_open_R1.H2 || n == ``OMA.R_Green26_green_26_variants_open_R1.large_prime || n == ``OMA.R_Green26_green_26_variants_open_R1.main then throwError "{root} reached excluded declaration {n}"
      if project (origin env n) then
        let some ci := env.checked.get.find? n | throwError "Missing {n}"
        if let .axiomInfo _ := ci then throwError "project axiom {n}"
        logInfo m!"G26_NODE {root} {origin env n} {n}"
        for dep in ci.getUsedConstantsAsSet do
          if project (origin env dep) then logInfo m!"G26_EDGE {root} {n} {dep}"
    if root == matrix || root == cube then
      for n in [``Green26BlockPermanent.permanent_blockTriangular, ``Green26BlockPermanent.exists_one_column_per_basis] do
        unless seen.contains n do throwError "{root} missing {n}"
    if root == cube then
      for n in [matrix, ``OMA.solution, ``OMA.R_Green26_green_26_variants_open_R1.H3, ``Green26.StandardCube, ``P8Alon.alon] do
        unless seen.contains n do throwError "cube missing {n}"
    if root == matrix && seen.contains ``OMA.solution then throwError "matrix theorem used H3"
end Green26Graph
