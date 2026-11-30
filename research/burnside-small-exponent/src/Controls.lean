import BurnsideSmallExponent

/-! Consumer and boundary checks for the frozen small-exponent formalization. -/

open BurnsideSmallExponent

namespace BurnsideReview

universe u

example {G : Type (u + 1)} [Group G] (fg : Group.FG G)
    (law : ∃ n : ℕ, 0 < n ∧ n ≤ 3 ∧ ∀ x : G, x ^ n = 1) : Finite G := by
  obtain ⟨n, hn, hs, hx⟩ := law
  exact finite_of_small_exponent fg hn hs hx

example (n : ℕ) : Nat.card (FreeExponentQuotient (Fin 0) n) = 1 := by
  let q : FreeGroup (Fin 0) →* FreeExponentQuotient (Fin 0) n := QuotientGroup.mk' _
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective _
  let _ := hs.subsingleton
  exact Nat.card_unique

theorem zero_rank_two :
    Group.FG (FreeExponentQuotient (Fin 2) 0) ∧
    (∀ x : FreeExponentQuotient (Fin 2) 0, x ^ (0 : ℕ) = 1) ∧
    Infinite (FreeExponentQuotient (Fin 2) 0) := by
  refine ⟨inferInstance, pow_zero, ?_⟩
  have trivialRelations : Subgroup.normalClosure
      {y : FreeGroup (Fin 2) | ∃ x : FreeGroup (Fin 2), y = x ^ (0 : ℕ)} = ⊥ := by
    apply le_antisymm _ bot_le
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨w, rfl⟩
    simp
  let letter : Unit → Fin 2 := fun _ => 0
  have inj : Function.Injective (FreeGroup.map letter) :=
    FreeGroup.map_injective (Function.injective_of_subsingleton _)
  unfold FreeExponentQuotient
  rw [trivialRelations]
  apply Infinite.of_injective _ (QuotientGroup.quotientBot.symm.injective.comp
    (inj.comp FreeGroup.freeGroupUnitEquivInt.symm.injective))

-- A separate check of every triple uses only the group operations and kernel reduction.
example : ∀ x y z : Fin 3,
    (⟨x.val, y.val, z.val⟩ : CubeHeisenberg) ^ 3 = 1 := by decide

private abbrev Literal := FreeGroup (Fin 2) ⧸
  Subgroup.normalClosure {y : FreeGroup (Fin 2) | ∃ x : FreeGroup (Fin 2), y = x ^ 3}

example : Finite Literal := by
  apply finite_at_three_using_R1_H2
  intro n
  exact ⟨inferInstance, power_law_freeExponentQuotient (Fin 2) n⟩

example : Nat.card Literal = 27 := card_freeExponentQuotient_two_three
noncomputable example : Literal ≃* CubeHeisenberg := cubeQuotientMulEquivHeisenberg

private def letter (i : Fin 2) : Literal := QuotientGroup.mk' _ (FreeGroup.of i)

private theorem eval_letter (i : Fin 2) :
    cubeQuotientMulEquivHeisenberg (letter i) = CubeHeisenberg.generators i := by
  change FreeGroup.lift CubeHeisenberg.generators (FreeGroup.of i) = _
  simp

theorem literal_noncommutative : ¬ Commute (letter 0) (letter 1) := by
  intro h
  have heq := congrArg (fun t : Literal => (cubeQuotientMulEquivHeisenberg t).z) h.eq
  simp only [map_mul, eval_letter] at heq
  exact (by decide : (CubeHeisenberg.generators 0 * CubeHeisenberg.generators 1).z ≠
    (CubeHeisenberg.generators 1 * CubeHeisenberg.generators 0).z) heq

-- Extract the witnesses in native order rather than invoking the delivered equivalence.
theorem native_iff :
    (type_of% @BoundedBurnsideProblem.bounded_burnside_problem) ↔
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G) (n : ℕ),
       4 ≤ n ∧ (∀ x : G, x ^ n = 1) ∧ Infinite G := by
  change (¬ ∀ (G : Type) (_ : Group G) (_ : Group.FG G) (n : ℕ),
    0 < n → (∀ x : G, x ^ n = 1) → Finite G) ↔ _
  constructor
  · intro h
    obtain ⟨G, hG⟩ := Classical.not_forall.mp h
    obtain ⟨ig, hg⟩ := Classical.not_forall.mp hG
    let _ : Group G := ig
    obtain ⟨fg, hf⟩ := Classical.not_forall.mp hg
    obtain ⟨n, hn⟩ := Classical.not_forall.mp hf
    obtain ⟨pos, rest⟩ := Classical.not_imp.mp hn
    obtain ⟨law, nf⟩ := Classical.not_imp.mp rest
    refine ⟨G, ig, fg, n, ?_, law, not_finite_iff_infinite.mp nf⟩
    by_contra! small
    exact nf (finite_of_small_exponent fg pos (by omega) law)
  · rintro ⟨G, ig, fg, n, large, law, hi⟩ allFinite
    exact not_finite_iff_infinite.mpr hi (allFinite G ig fg n (by omega) law)

example : type_of% @native_iff := bounded_burnside_iff_counterexample_at_least_four

#print axioms native_iff
#print axioms literal_noncommutative
#print axioms zero_rank_two
#print axioms BoundedBurnsideProblem.bounded_burnside_problem

open Lean in
run_cmd
  let original ← collectAxioms ``BoundedBurnsideProblem.bounded_burnside_problem
  unless original.contains ``sorryAx do throwError "expected the catalogue placeholder"
  let env ← getEnv
  let some idx := env.getModuleIdx? `BurnsideSmallExponent | throwError "missing frozen module"
  let names := env.header.moduleData[idx.toNat]!.constNames
  unless names.contains ``card_freeExponentQuotient_two_three do throwError "missing endpoint"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let deps ← collectAxioms name
    let extra := deps.filter fun a => !(allowed.contains a)
    unless extra.isEmpty do throwError "{name} has unexpected axioms {extra}"
  logInfo m!"Checked allowed transitive axioms for all {names.size} constants in the imported frozen module."

end BurnsideReview
