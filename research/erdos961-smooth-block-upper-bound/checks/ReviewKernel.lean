import Lean

open Lean Elab Command

namespace ReviewKernel

def objectKind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

def jsonNames (ns : Array Name) : Json := toJson ((ns.qsort Name.lt).map Name.toString)

def lookup (env : Environment) (n : Name) : CommandElabM ConstantInfo := do
  let some c := env.checked.get.find? n | throwError "missing kernel constant {n}"
  return c

partial def walk (env : Environment) (todo : List Name) (seen axs : NameSet) :
    CommandElabM (NameSet × NameSet) := do
  match todo with
  | [] => return (seen, axs)
  | n :: tail =>
    if seen.contains n then return ← walk env tail seen axs
    let c ← lookup env n
    return ← walk env (c.getUsedConstantsAsSet.toList ++ tail) (seen.insert n)
      (if c.isAxiom then axs.insert n else axs)

def standard := #[`Classical.choice, `Quot.sound, `propext]

def kernelCensus (mods roots : Array Name) (output : String) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let mut containers := #[]
  let mut allKernel : NameSet := {}
  let mut allCompiler : NameSet := {}
  let mut candidateKernel : NameSet := {}
  for m in mods do
    let p ← findOLean m
    let (o, _) ← readModuleData p
    unless !o.isModule && o.constNames == o.constants.map (·.name) do throwError "partial object {m}"
    let mut rows := #[]
    for raw in o.constants do
      let n := raw.name
      let c ← lookup env n
      let some a := raw.value? true | throwError "no body for {n}"
      let some b := c.value? true | throwError "no imported body for {n}"
      unless Expr.equal c.type raw.type && Expr.equal a b do throwError "wrong imported declaration {n}"
      unless !allKernel.contains n && !c.isUnsafe && !c.isAxiom do throwError "bad kernel entry {n}"
      allKernel := allKernel.insert n
      if m != `NativeConsumers then candidateKernel := candidateKernel.insert n
      let axs ← collectAxioms n
      unless axs.all standard.contains do throwError "unexpected axiom for {n}: {axs}"
      rows := rows.push <| Json.mkObj [("name",toJson n.toString),("kind",toJson (objectKind c)),
        ("private",toJson (isPrivateName n)),("identical_to_imported_type_and_body",toJson true),
        ("axioms",jsonNames axs),("used_constants",jsonNames c.getUsedConstantsAsSet.toArray)]
    let mut extras := #[]
    for n in o.extraConstNames do
      let inRaw := o.constNames.contains n
      let c := env.checked.get.find? n
      unless inRaw == c.isSome do throwError "unaccounted extra constant {n}"
      if !inRaw then allCompiler := allCompiler.insert n
      extras := extras.push <| Json.mkObj [("name",toJson n.toString),("kernel",toJson c.isSome)]
    let mut imports := #[]
    for i in o.imports do
      let ip ← findOLean i.module
      imports := imports.push <| Json.mkObj [("name",toJson i.module.toString),("path",toJson ip.toString)]
    containers := containers.push <| Json.mkObj [("module",toJson m.toString),("object",toJson p.toString),
      ("direct_imports",Json.arr imports),("constants",Json.arr rows),("extraConstNames",Json.arr extras)]
  let (union, axs) ← walk env allKernel.toList {} {}
  unless axs.toArray.qsort Name.lt == standard.qsort Name.lt do throwError "union has unexpected axioms {axs.toArray}"
  unless allCompiler.toArray.all (fun n => !union.contains n) do throwError "compiler-only reference in union"
  let (candidateUnion, candidateAxs) ← walk env candidateKernel.toList {} {}
  unless candidateAxs.toArray.qsort Name.lt == standard.qsort Name.lt do throwError "candidate union axioms"
  let mut walks := #[]
  for root in roots do
    let (seen, used) ← walk env [root] {} {}
    unless used.toArray.qsort Name.lt == standard.qsort Name.lt do throwError "unexpected root axioms {root}"
    let modOf (n : Name) := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
    let native := seen.toArray.filter (fun n => modOf n == some `FormalConjectures.ErdosProblems.«961»)
    let otherFC := seen.toArray.filter fun n => (modOf n).any fun m =>
      (`FormalConjecturesForMathlib).isPrefixOf m || (`FormalConjecturesUtil).isPrefixOf m ||
      (`OMAReductions).isPrefixOf m || ((`FormalConjectures).isPrefixOf m && m != `FormalConjectures.ErdosProblems.«961»)
    let central := #[`Nat.pow_factorization_choose_le, `Nat.pow_le_choose, `Nat.sInf_mem, `Nat.sInf_le,
      `Nat.mem_smoothNumbers', `Erdos1100H1Proof.zR, `Erdos1100H1Proof.zm, `SelbergWeights.exists_bounded_weights,
      `Erdos961Gap.hasLargeFactor_near, `Erdos961Gap.hasLargeFactor_intermediate, `Erdos961Gap.hasLargeFactor_far]
    let candidate := seen.toArray.filter allKernel.contains
    walks := walks.push <| Json.mkObj [("root",toJson root.toString),("visited",toJson seen.size),
      ("axioms",jsonNames used.toArray),("candidate_and_consumer",jsonNames candidate),
      ("native_961",jsonNames native),("other_fc_support_or_reductions",jsonNames otherFC),
      ("selected_dependencies",jsonNames (central.filter seen.contains))]
  let r := Json.mkObj [("modules",Json.arr containers),("walks",Json.arr walks),
    ("all_kernel",toJson allKernel.size),("all_compiler_only",toJson allCompiler.size),
    ("candidate_kernel",toJson candidateKernel.size),("candidate_transitive_count",toJson candidateUnion.size),
    ("candidate_union_axioms",jsonNames candidateAxs.toArray), ("union_transitive_count",toJson union.size),("union_axioms",jsonNames axs.toArray)]
  IO.FS.writeFile output (r.compress ++ "\n")
  logInfo m!"{mods.size} objects, {allKernel.size} kernel declarations, {allCompiler.size} compiler-only names, {union.size} transitively visited"

def diagnostic (output : String) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let roots := #[`Erdos961.Erdos961Prop, `Erdos961.erdos_961.sylvester_schur,
    `Erdos961.erdos_961.variants.well_defined, `Erdos961.f, `Erdos961GapProbe.exactType_Iff,
    `Erdos961GapProbe.f_reflexive, `Erdos961GapProbe.flooredConsumer, `Review961Diagnostic.original_ub]
  let chain := #[`Erdos961GapProbe.f_reflexive,`Erdos961.f,`Erdos961.erdos_961.variants.well_defined,
    `Erdos961.erdos_961.sylvester_schur,`sorryAx]
  for (a,b) in chain.zip (chain.extract 1 chain.size) do
    let c ← lookup env a
    unless c.getUsedConstantsAsSet.contains b do throwError "lost direct edge {a} to {b}"
  let mut rows := #[]
  for n in roots do
    let (seen,axs) ← walk env [n] {} {}
    let builtin ← collectAxioms n
    let expected := if n == `Erdos961.Erdos961Prop then standard else standard.push `sorryAx
    unless axs.toArray.qsort Name.lt == expected.qsort Name.lt && builtin.qsort Name.lt == expected.qsort Name.lt do
      throwError "unexpected diagnostic {n} {axs.toArray}"
    if n == `Review961Diagnostic.original_ub && seen.contains `Erdos961.erdos_961.variants.erdos_upper_bound then
      throwError "diagnostic used the registered placeholder proof"
    rows := rows.push <| Json.mkObj [("root",toJson n.toString),("visited",toJson seen.size),
      ("axioms",jsonNames axs.toArray),("builtin_axioms",jsonNames builtin)]
  IO.FS.writeFile output ((Json.mkObj [("walks",Json.arr rows),
    ("checked_direct_path",toJson (chain.map Name.toString))]).compress ++ "\n")
  logInfo m!"Verified {roots.size} diagnostic walks and all {chain.size-1} direct edges."

end ReviewKernel
