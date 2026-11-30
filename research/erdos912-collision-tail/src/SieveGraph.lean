import PrimePairSieveDonor
import Lean

/-! Compare the donor-local closure, including all outgoing references, of the exact pair bound. -/

open Lean Elab Command

private def localTo (env : Environment) (moduleName name : Name) : Bool :=
  (env.getModuleIdxFor? name).any fun i => env.header.moduleNames[i.toNat]! == moduleName

private partial def localClosure (env : Environment) (moduleName : Name) :
    List Name → NameSet → NameSet
  | [], seen => seen
  | decl :: rest, seen =>
    if seen.contains decl then
      localClosure env moduleName rest seen
    else
      let refs := ((env.find? decl).map (·.getUsedConstantsAsSet.toArray.toList)).getD []
      localClosure env moduleName ((refs.filter (localTo env moduleName)) ++ rest) (seen.insert decl)

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let moduleName := `PrimePairSieveDonor
  let root := ``Erdos884.prime_pairs_bound
  let canonical (name : Name) := name.replacePrefix (`_private ++ moduleName) `_private.PrimePairSieve
  for decl in (localClosure env moduleName [root] {}).toArray do
    let some info := env.find? decl | throwError "unavailable donor declaration {decl}"
    let uses := (info.getUsedConstantsAsSet.toArray.map canonical).qsort Name.lt
    let row := Json.mkObj [("decl", toJson (canonical decl).toString), ("uses", toJson (uses.map Name.toString))]
    logInfo m!"SIEVE_DEP {row.compress}"

#print axioms Erdos884.prime_pairs_bound
