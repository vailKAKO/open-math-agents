import PrimeNumberTheoremDonor
import Lean

/-! Export the donor-local transitive dependency graph of the inclusive real-argument PNT. -/

open Lean Elab Command

private def localTo (env : Environment) (moduleName name : Name) : Bool :=
  (env.getModuleIdxFor? name).any (fun i => env.header.moduleNames[i.toNat]! == moduleName)

private partial def pntLocalClosure (env : Environment) (moduleName : Name) : List Name → NameSet → NameSet
  | [], seen => seen
  | x :: xs, seen =>
    if seen.contains x then pntLocalClosure env moduleName xs seen
    else
      let used := ((env.find? x).map (·.getUsedConstantsAsSet.toArray.toList)).getD []
      pntLocalClosure env moduleName ((used.filter (localTo env moduleName)) ++ xs) (seen.insert x)

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let root := ``OMAPNT.tendsto_primeCounting_div
  let moduleName := `PrimeNumberTheoremDonor
  let canonical (name : Name) := name.replacePrefix (`_private ++ moduleName) `_private.PrimeNumberDonor
  for decl in (pntLocalClosure env moduleName [root] {}).toArray do
    let some info := env.find? decl | throwError "unavailable donor declaration {decl}"
    let uses := (info.getUsedConstantsAsSet.toArray.map canonical).qsort Name.lt
    let row := Json.mkObj [("decl", toJson (canonical decl).toString), ("uses", toJson (uses.map Name.toString))]
    logInfo m!"PNT_DEP {row.compress}"

#print axioms OMAPNT.tendsto_primeCounting_div
