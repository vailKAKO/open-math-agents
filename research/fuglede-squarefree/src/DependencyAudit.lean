import SquarefreeFuglede

/-! Inspect the checked proof-expression dependencies for the square-free transversality and tiling theorems. -/

namespace FugledeSquarefreeDependencyAudit
open Lean

private def moduleOf (env : Environment) (decl : Name) : Name :=
  (env.getModuleIdxFor? decl).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD .anonymous

private def auditedModule (name : Name) : Bool :=
  (`FugledeAudit).isPrefixOf name || name == `FugledePrimePower ||
    name == `MixedPrimeFuglede || name == `SquarefreeFuglede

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
  for k in [`sorryAx, `FugledeAudit.square_free_spectral_sets_tile,
      `FugledeAudit.half_order_spectral_set_tiles, `FugledeAudit.squareFreeEquivalenceStatement,
      `FugledeMixedPrime.uniformComplement_mixedPrimes, `FugledePrimePower.exists_complement_primePow] do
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
  let tr := `FugledeSquarefree.spectral_transversal
  let tiles := `FugledeSquarefree.canonical_tiles
  let single := `FugledeSquarefree.squarefree_individual
  let common := `FugledeSquarefree.squarefree_common
  let odd := `FugledeAudit.automatic_prime_step_descent
  let anyPrime := `FugledeAudit.spectral_physical_projection_injective_any_prime
  let frequency := `FugledeAudit.spectral_frequency_projection_injective_any_prime
  let twice := `FugledeAudit.squarefree_dvd_twice_of_odd_primes_dvd
  let orders := `FugledeAudit.size_eq_order_or_half
  inspect env anyPrime [frequency, `FugledeAudit.prime_root_zero_sum_card_divisible,
    `FugledeAudit.spectral_pair_swap, `FugledeAudit.coprime_prime_coefficient_rigidity]
  inspect env tr [odd, anyPrime, frequency, twice, orders, `ZMod.castHom_comp]
  inspect env tiles [tr, `FugledeSquarefree.canonicalComplement,
    `FugledeAudit.quotient_lifts_exact_tiling, `FugledeMixedPrime.spectralPair_matches,
    `FugledePrimePower.literalPhase_eq_stdAddChar]
  inspect env common [tiles]
  inspect env single [common, `FugledePrimePower.individual_of_common]

end FugledeSquarefreeDependencyAudit
