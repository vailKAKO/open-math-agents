import SnailCertificate

open Lean

private partial def localDependencies (env : Environment) (mod : ModuleIdx)
    (seen : Std.HashSet Name) (name : Name) : Std.HashSet Name := Id.run do
  if seen.contains name || env.getModuleIdxFor? name != some mod then return seen
  let some info := env.checked.get.find? name | return seen
  let names := info.type.getUsedConstants ++
    ((info.value? true).map Expr.getUsedConstants).getD #[]
  return names.foldl (localDependencies env mod) (seen.insert name)

run_cmd
  let env ← getEnv
  let root := ``Unit08.Erdos1070.snailCertificate
  let some mod := env.getModuleIdxFor? root | throwError "missing certificate module"
  let deps := localDependencies env mod {} root
  let mut required := #["certificate_sound", "finish", "full_certificate",
    "rowAudit", "massAudit", "chunkedAudit", "adj_fin_check", "denominator", "numerator"]
  for (stem, count) in [("mg", 61), ("a", 56), ("n", 56), ("j", 55)] do
    for i in [:count] do
      required := required.push (stem ++ toString i)
  for suffix in required do
    let name := mkPrivateNameCore `SnailCertificate (.str `SnailCoordinates suffix)
    unless deps.contains name do throwError "{name} is outside the certificate dependencies"
  let actual ← collectAxioms root
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless actual.size == allowed.size && allowed.all actual.contains do
    throwError "unexpected axiom set {actual}"
  logInfo m!"The exported theorem reaches {deps.size} local declarations. Verified {required.size} names, including 61 motion batches, 56 leaf computations, 56 leaf proofs and 55 branch joins."

#print axioms Unit08.Erdos1070.snailCertificate
