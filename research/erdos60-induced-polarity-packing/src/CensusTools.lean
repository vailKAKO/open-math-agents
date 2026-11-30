import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Census of the kernel declarations owned by freshly imported mathematical modules. -/

namespace PackingCensus

open Lean Elab Command

private def kind : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient" | .axiomInfo _ => "axiom"

/-- Cross-check serialized declarations against the kernel's module ownership index.
Compiler-only extra names without a kernel declaration are counted separately. -/
def dump (modules : Array Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let kernel := env.checked.get
  let ids ← modules.mapM fun m => do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    return idx
  let owned := kernel.constants.fold (init := ({} : NameSet)) fun acc n _ =>
    if (kernel.const2ModIdx[n]?).any ids.contains then acc.insert n else acc
  let mut found : NameSet := {}
  for m in modules, idx in ids do
    let md := env.header.moduleData[idx.toNat]!
    let mut names : NameSet := {}
    for n in md.constNames do
      if names.contains n then throwError "Duplicate serialized declaration {n}"
      names := names.insert n
    unless md.constNames == md.constants.map (·.name) do throwError "Inconsistent module data for {m}"
    let mut compilerOnly := #[]
    for n in md.extraConstNames do
      if (kernel.find? n).isSome && kernel.const2ModIdx[n]? == some idx then
        names := names.insert n
      else
        compilerOnly := compilerOnly.push n.toString
    let mut rows := #[]
    for n in names.toArray.qsort Name.lt do
      unless kernel.const2ModIdx[n]? == some idx do throwError "Wrong kernel owner for {n}"
      let some ci := kernel.find? n | throwError "Missing declaration {n}"
      let deps ← Lean.collectAxioms n
      let ax := (deps.qsort Name.lt).map (·.toString)
      rows := rows.push <| Json.mkObj [("name", toJson n.toString), ("kind", toJson (kind ci)),
        ("private", toJson (isPrivateName n)), ("unsafe", toJson ci.isUnsafe), ("axioms", toJson ax)]
      found := found.insert n
    IO.println <| "CENSUS " ++ (Json.mkObj [("module", toJson m.toString),
      ("serialized_count", toJson md.constNames.size), ("declarations", Json.arr rows),
      ("compiler_only", toJson compilerOnly)]).compress
  unless found.toList == owned.toList do throwError "Kernel and serialized declaration inventories differ"

end PackingCensus
