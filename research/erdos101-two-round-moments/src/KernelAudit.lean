import ReviewInterface
import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10
import FormalConjectures.ErdosProblems.«101»
import FormalConjecturesForMathlib.Geometry.«2d»
import Lean

/-! Inspect the constants in the rebuilt modules, including private proof terms. -/

open Lean
open Lean.Elab.Command

namespace TwoRoundAudit

private def owner (e : Environment) (n : Name) : Name :=
  (e.getModuleIdxFor? n).map (fun i => e.header.moduleNames[i.toNat]!) |>.getD .anonymous

private def deps (c : ConstantInfo) : NameSet :=
  match c with
  | .recInfo v => v.rules.foldl (fun s r => (s.insert r.ctor) ++ r.rhs.getUsedConstantsAsSet)
      c.getUsedConstantsAsSet
  | .ctorInfo v => c.getUsedConstantsAsSet.insert v.induct
  | _ => c.getUsedConstantsAsSet

private partial def closure (e : Environment) (mods : Array Name) (todo : List Name)
    (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: ns =>
    if seen.contains n || !mods.contains (owner e n) then closure e mods ns seen
    else
      let c := (e.checked.get.find? n).get!
      closure e mods ((deps c).toList ++ ns) (seen.insert n)

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "definition" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quotient" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

private def names (s : NameSet) := (s.toArray.qsort Name.lt).map Name.toString

private def emit (tag : String) (fields : List (String × Json)) : CommandElabM Unit :=
  logInfo m!"E101 { (Json.mkObj (("record", toJson tag) :: fields)).compress }"

private partial def sameBinders (a b : Expr) : Bool :=
  if a.equal b then true else
  match a, b with
  | .app f x, .app g y => sameBinders f g && sameBinders x y
  | .lam _ t x i, .lam _ u y j
  | .forallE _ t x i, .forallE _ u y j => i == j && sameBinders t u && sameBinders x y
  | .letE _ t v x i, .letE _ u w y j =>
    i == j && sameBinders t u && sameBinders v w && sameBinders x y
  | .mdata i x, .mdata j y => i == j && sameBinders x y
  | .proj n i x, .proj m j y => n == m && i == j && sameBinders x y
  | _, _ => false

private def compareDonor (e : Environment) (copy donor : Name) : CommandElabM Unit := do
  let left := closure e #[owner e copy] [copy]
  let right := closure e #[owner e donor] [donor]
  let rename (v : Expr) := v.replace fun t => match t with
    | .const n us => if left.contains n then some (.const (n.replacePrefix copy donor) us) else none
    | _ => none
  unless left.size == right.size && left.size > 1 do throwError "incomplete donor closure {copy}"
  for n in left.toArray.qsort Name.lt do
    let d := n.replacePrefix copy donor
    unless copy.isPrefixOf n && right.contains d do throwError "unpaired helper {n}, {d}"
    let l := (e.checked.get.find? n).get!
    let r := (e.checked.get.find? d).get!
    let some lv := l.value? true | throwError "missing retained body {n}"
    let some rv := r.value? true | throwError "missing donor body {d}"
    let t := rename l.type
    let v := rename lv
    unless kind l == kind r && l.levelParams == r.levelParams && l.isUnsafe == r.isUnsafe &&
        t.eqv r.type && v.eqv rv && sameBinders t r.type && sameBinders v rv do
      throwError "donor expression mismatch {n}, type {t.eqv r.type}, value {v.eqv rv}"
    emit "donor" [("copy", toJson n.toString), ("donor", toJson d.toString),
      ("exact_type_after_rename", toJson (t.equal r.type)), ("exact_body_after_rename", toJson (v.equal rv)),
      ("same_except_bound_variable_names", toJson true), ("alpha_type_after_rename", toJson true),
      ("alpha_body_after_rename", toJson true)]

-- Check the instance arguments in the hypotheses as well as the conclusion.
private def checkInstances (n : Name) (needInter : Bool) : CommandElabM Unit := do
  liftTermElabM do
    let info ← getConstInfo n
    Meta.forallTelescope info.type fun xs result => do
      let mut expressions := #[result]
      let mut dec := none
      for x in xs do
        let ty ← Meta.inferType x
        expressions := expressions.push ty
        if ty.isAppOf `DecidableEq then dec := some x
      let some inst := dec | throwError "no equality binder at {n}"
      for (f, arity, pos) in [(`Finset.instInter, 2, 1), (`Pi.instFintype, 5, 2)] do
        if f == `Finset.instInter && !needInter then continue
        let here := fun (t : Expr) => t.isAppOfArity f arity && t.getArg! 0 == xs[0]!
        unless expressions.any (fun v => (v.find? here).isSome) do throwError "missing {f} at {n}"
        if expressions.any (fun v => (v.find? (fun t => here t && t.getArg! pos != inst)).isSome) then
          throwError "different equality instance for {f} at {n}"
  emit "instances" [("name", toJson n.toString), ("intersection", toJson needInter),
    ("function_enumeration", toJson true)]

set_option maxHeartbeats 0 in
run_cmd do
  let e := (← getEnv).setExporting false
  let base := `OMAReductions.R_Erdos101_erdos_101_R3
  let mods := e.header.moduleNames.filter fun m =>
    m.toString.startsWith base.toString || #[`FormalConjectures.ErdosProblems.«101»,
      `FormalConjecturesForMathlib.Geometry.«2d», `AnchorOverlap, `TwoRoundMoments,
      `NativeMomentConsumer, `NativeInterface, `ReviewInterface].contains m
  let lib := (← findOLean `ReviewInterface).parent.get!
  for m in mods do
    let object ← findOLean m
    unless object == modToFilePath lib m "olean" do throwError "import outside review overlay {m}"
    let md := e.header.moduleData[(e.getModuleIdx? m).get!.toNat]!
    unless md.constNames == md.constants.map (·.name) && !md.constNames.isEmpty do
      throwError "incomplete kernel inventory in {m}"
    let extra := md.extraConstNames.filter fun n => !md.constNames.contains n
    for n in extra do
      if (e.checked.get.find? n).isSome then throwError "unaccounted kernel object {n}"
    emit "module" [("name", toJson m.toString), ("count", toJson md.constNames.size),
      ("object", toJson (modToFilePath "overlay" m "olean").toString),
      ("extra_metadata", toJson (extra.map Name.toString))]
    for n in md.constNames do
      let some c := e.checked.get.find? n | throwError "missing actual declaration {n}"
      let axs ← collectAxioms n
      let placeholder := n == `Erdos101.erdos_101
      if c.isUnsafe || c.isAxiom || !(axs.all fun a =>
          #[`propext, `Classical.choice, `Quot.sound].contains a || (placeholder && a == `sorryAx)) ||
          (placeholder && !axs.contains `sorryAx) then
        throwError "unexpected declaration or transitive axioms {n} {axs}"
      emit "constant" [("name", toJson n.toString), ("module", toJson m.toString),
        ("kind", toJson (kind c)), ("private", toJson (isPrivateName n)),
        ("axioms", toJson ((axs.qsort Name.lt).map Name.toString)),
        ("dependencies", toJson (names (deps c)))]
  let scottMod := `OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1
  let scott := `OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1
  let last := `OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1
  let unique := mkPrivateNameCore `AnchorOverlap `Erdos101TwoRound.line_eq_of_mem_mem
  let capacity := mkPrivateNameCore `AnchorOverlap `Erdos101TwoRound.secant_nonanchor_le_two
  compareDonor e unique (mkPrivateNameCore scottMod (scott ++ `line_eq_of_mem_mem))
  compareDonor e capacity `OMA.R_Erdos101_erdos_101_R3_H2_R10.secant_nonanchor_le_two
  let vertex := `Erdos101TwoRound.native_star_failure
  let four := `OMA.R_Erdos101_erdos_101_R3_H2_R2.four_card
  for start in [vertex, `TwoRoundReview.from_native_inputs, `Erdos101TwoRoundProbe.native_consumer,
      `TwoRoundReview.read_recovery_field] do
    let used := closure e mods [start]
    let mut must := #[]
    if start == vertex || start == `TwoRoundReview.from_native_inputs then
      must := #[vertex, capacity, unique, four, `EuclideanGeometry.NonCollinearFor,
        `EuclideanGeometry.linesWithPointsFor, `Erdos101TwoRound.mean_weight_mul,
        `Erdos101TwoRound.mean_square_deviation, `Erdos101TwoRound.mean_failure_le,
        `Erdos101TwoRound.choose_star_contacts, `Erdos101TwoRound.overlapping_carriers_card_le,
        `Erdos101TwoRound.heavily_overlapping_carriers_card_le]
      for bad in [last ++ `main, last ++ `H1, last ++ `H2, `Erdos101.erdos_101] do
        if used.contains bad then throwError "support reaches {bad}"
      if start != vertex then must := must ++ #[`Erdos101TwoRound.choose_native_witnesses,
        `Erdos101TwoRound.AnchorWitness.support_card]
    else if start == `Erdos101TwoRoundProbe.native_consumer then
      must := #[last ++ `main, last ++ `H1, last ++ `H2, scott ++ `H2, `AnchorScale.parameters]
    else must := #[last ++ `H1]
    unless must.all used.contains do throwError "missing edges at {start}: {must.filter (!used.contains ·)}"
    emit "closure" [("root", toJson start.toString), ("project", toJson (names used))]
  for (n, inter) in [(`Erdos101TwoRound.mean_weight, false), (`Erdos101TwoRound.mean_weight_mul, true),
      (`Erdos101TwoRound.mean_square_deviation, true), (`Erdos101TwoRound.mean_failure_le, true)] do
    checkInstances n inter

end TwoRoundAudit
