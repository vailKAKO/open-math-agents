import Lean.Elab.Command
import Lean.Util.ForEachExpr

/-! Inspect locally rebuilt proof terms and their imported dependency boundaries. -/

namespace PackingReviewAudit

open Lean Elab Command

private def references (c : ConstantInfo) : IO NameSet := do
  let found ← IO.mkRef ({} : NameSet)
  let add := fun n => found.modify (·.insert n)
  let scan := fun (e : Expr) => e.forEach fun part => do
    match part with
    | .const n _ | .proj n _ _ => add n
    | _ => pure ()
  scan c.type
  if let some v := c.value? (allowOpaque := true) then scan v
  for n in c.all do if n != c.name then add n
  match c with
  | .inductInfo v => v.ctors.forM add
  | .ctorInfo v => add v.induct
  | .recInfo v => for rule in v.rules do add rule.ctor; scan rule.rhs
  | _ => pure ()
  found.get

/-- Traverse the actual kernel declarations in the named modules and record the first
external constant on each branch. This also follows generated definitions and projections. -/
def dump (modules roots : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let kernel := env.checked.get
  let owner := fun n => (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD env.mainModule
  let mut pending := roots.toList
  let mut visited : NameSet := {}
  let mut rows := #[]
  while let n :: tail := pending do
    pending := tail
    if visited.contains n then continue
    visited := visited.insert n
    let some c := kernel.find? n | throwError "Missing kernel declaration {n}"
    unless modules.contains (owner n) do throwError "Unexpected root module for {n}: {owner n}"
    let ds := (← references c).toArray.qsort Name.lt
    let dsJson := ds.map fun d => Json.arr #[toJson d.toString,toJson (owner d).toString]
    let kind := match c with
      | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom" | .quotInfo _ => "quotient" | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
    rows := rows.push <| Json.mkObj [
      ("name",toJson n.toString), ("owner",toJson (owner n).toString),
      ("kind",toJson kind), ("unsafe",toJson c.isUnsafe),
      ("has_value",toJson (c.value? (allowOpaque := true)).isSome), ("deps",Json.arr dsJson)]
    for d in ds do
      if modules.contains (owner d) && !visited.contains d then pending := d :: pending
  IO.println (Json.arr rows).compress

end PackingReviewAudit
