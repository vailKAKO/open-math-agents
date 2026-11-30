import Lean

open Lean

namespace ObjectComparison

structure Inventory where
  constants : NameMap ConstantInfo
  extras : Array Name
  imports : Array Name

def load (p : System.FilePath) : IO Inventory := do
  let (d, _) ← readModuleData p
  unless !d.isModule && d.constNames == d.constants.map (·.name) do
    throw <| IO.userError s!"unexpected module format in {p}"
  return ⟨d.constants.foldl (fun m c => m.insert c.name c) {}, d.extraConstNames.qsort Name.lt,
    d.imports.map (·.module)⟩

def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

def mutualNames : ConstantInfo → List Name
  | .thmInfo t => t.all
  | .defnInfo t => t.all
  | .opaqueInfo t => t.all
  | _ => []

partial def reach (o : Inventory) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: tail =>
    if seen.contains n then reach o tail seen else
    match o.constants.find? n with
    | none => reach o tail seen
    | some c => reach o (c.getUsedConstantsAsSet.toList ++ tail) (seen.insert n)

def names (ns : Array Name) : Json := toJson (ns.map Name.toString)
def sorted (ns : NameSet) := ns.toArray.qsort Name.lt

def compare (source cut : Inventory) (isTheta : Bool) : IO Json := do
  let roots := if isTheta then [`Erdos1100H1Proof.zR, `Erdos1100H1Proof.zm] else
      [`SelbergWeights.exists_bounded_weights]
  let within := reach cut roots
  let fullWithin := reach source roots
  let sharedRoots := if isTheta then roots else roots.flatMap fun n =>
    match cut.constants.find? n with
    | none => []
    | some c => c.getUsedConstantsAsSet.toList.filter fun r => cut.constants.contains r && source.constants.contains r
  let sharedFull := reach source sharedRoots
  let sharedCut := reach cut sharedRoots
  let mut lost : NameSet := {}
  let mut rows := #[]
  let mut bad := #[]
  let missing := cut.extras.filter fun n => !cut.constants.contains n
  let mut extraUsed : NameSet := {}
  for (n,b) in cut.constants.toList do
    let refs := b.getUsedConstantsAsSet
    for d in missing do
      if refs.contains d then extraUsed := extraUsed.insert d
    let base := [("name",toJson n.toString),("kind",toJson (kind b)),("reachable",toJson (within.contains n)),
      ("local_dependencies", names ((sorted refs).filter cut.constants.contains)),
      ("direct_reference_count",toJson refs.size)]
    match source.constants.find? n with
    | none =>
      rows := rows.push <| Json.mkObj <| base ++ [("in_full",toJson false)]
      if isTheta || !n.toString.contains "exists_bounded_weights" then bad := bad.push n
    | some a =>
      let some x := a.value? true | throw <| IO.userError s!"no full body {n}"
      let some y := b.value? true | throw <| IO.userError s!"no retained body {n}"
      for d in a.getUsedConstantsAsSet.toArray do
        if source.constants.contains d && !cut.constants.contains d then lost := lost.insert d
      let md := kind a == kind b && a.levelParams == b.levelParams && a.hints == b.hints &&
        mutualNames a == mutualNames b && (match a, b with
          | .defnInfo c, .defnInfo d => c.safety == d.safety
          | _,_ => a.isUnsafe == b.isUnsafe)
      let ty := Expr.equal a.type b.type
      let body := Expr.equal x y
      let refsEq := sorted a.getUsedConstantsAsSet == sorted refs
      rows := rows.push <| Json.mkObj <| base ++ [("in_full",toJson true),("metadata_equal",toJson md),
        ("literal_type_equal",toJson ty),("literal_body_equal",toJson body),
        ("alpha_type_equal",toJson (a.type == b.type)),("alpha_body_equal",toJson (x == y)),
        ("refs_equal",toJson refsEq)]
      if !(md && ty && body && refsEq) then bad := bad.push n
  let originalNames := source.constants.toList.map (·.1)
  return Json.mkObj [
    ("same_module_name",toJson true), ("rows",Json.arr rows), ("roots",names roots.toArray),
    ("candidate_reached",names (sorted within)), ("full_reached_from_same_roots",names (sorted fullWithin)),
    ("full_names", names (originalNames.toArray.qsort Name.lt)),
    ("full_extras",names source.extras), ("candidate_extras",names cut.extras),
    ("compiler_only_candidate",names missing), ("compiler_only_referenced_by_kernel",names (sorted extraUsed)),
    ("full_imports",names source.imports),("candidate_imports",names cut.imports),
    ("shared_entry_points",names sharedRoots.toArray), ("full_from_shared_entries",names (sorted sharedFull)),
    ("cut_from_shared_entries",names (sorted sharedCut)), ("lost_local_dependencies", names (sorted lost)),
    ("differences", names bad),
    ("pass",toJson (bad.isEmpty && lost.isEmpty && extraUsed.isEmpty && sorted sharedFull == sorted sharedCut &&
      !sharedRoots.isEmpty && (!isTheta || sorted within == sorted fullWithin)))]

end ObjectComparison

def main (args : List String) : IO Unit := do
  let [mode, full, candidate, out] := args | throw <| IO.userError "expected mode, full, candidate, output"
  let r ← ObjectComparison.compare (← ObjectComparison.load full) (← ObjectComparison.load candidate) (mode == "theta")
  IO.FS.writeFile out (r.compress ++ "\n")
  unless (r.getObjValAs? Bool "pass").toOption == some true do throw <| IO.userError "comparison failed"
  IO.println s!"Wrote actual constant, expression and metadata comparison to {out}"
