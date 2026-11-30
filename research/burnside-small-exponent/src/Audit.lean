import Controls
import OMAReductions.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1

/-! The equality identifies the remaining registered proposition. It supplies no witness for it. -/

example : OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1.H2 ↔
    let N := Subgroup.normalClosure
      {y : FreeGroup (Fin 2) | ∃ x : FreeGroup (Fin 2), y = x ^ 667}
    ∀ a b : List (Fin 2),
      (∀ l u r : List (Fin 2), u ≠ [] → a ≠ l ++ u ++ u ++ u ++ r) →
      (∀ l u r : List (Fin 2), u ≠ [] → b ≠ l ++ u ++ u ++ u ++ r) →
      QuotientGroup.mk' N (a.map FreeGroup.of).prod =
        QuotientGroup.mk' N (b.map FreeGroup.of).prod → a = b := Iff.rfl

#print axioms OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1.main
#print axioms OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R1.main

open Lean in
run_cmd
  let env ← getEnv
  let some idx := env.getModuleIdx? `BurnsideSmallExponent | throwError "missing frozen module"
  let names := env.header.moduleData[idx.toNat]!.constNames
  unless names.size == 115 do throwError "expected 115 constants in the frozen module"
  let allowed := #[``Classical.choice, ``Quot.sound, ``propext]
  for name in names do
    let actual ← collectAxioms name
    unless actual.all allowed.contains do throwError "{name} depends on unexpected axioms {actual}"
    let labels := (allowed.filter actual.contains).toList.map Name.toString
    logInfo m!"FROZEN_DECL {name.toString} [{String.intercalate "," labels}]"
