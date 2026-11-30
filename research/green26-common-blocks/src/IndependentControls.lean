import Green26Structured

/-! Independent consumer and boundary checks for the common-block Green 26 result. -/

namespace Green26Independent
open Green26BlockPermanent
open scoped Pointwise

theorem uniform_budget (p : ℕ) [Fact p.Prime] (d : ℕ) :
    ∃ C : ℕ, C = (p-1)*d ∧
      (∀ (n r : ℕ) (b : Fin n → Fin r), (∀ a, Fintype.card {j : Fin n // b j = a} ≤ d) →
        ∀ B : Fin C → Matrix (Fin n) (Fin n) (ZMod p), (∀ i, IsUnit (B i).det) →
          (∀ i, (B i).BlockTriangular b) →
            ∃ σ : Fin (p-1) × Fin n ↪ Fin C × Fin n,
              (Matrix.of fun u v : Fin (p-1) × Fin n => B (σ v).1 u.2 (σ v).2).permanent ≠ 0) ∧
      (∀ (n r : ℕ) (b : Fin n → Fin r), (∀ a, Fintype.card {j : Fin n // b j = a} ≤ d) →
        ∀ A : Fin C → Set (𝔽 p n), (∀ i, ∃ φ : 𝔽 p n ≃ₗ[ZMod p] 𝔽 p n,
          A i = φ '' Green26.StandardCube n ∧
          (LinearMap.toMatrix' (φ : 𝔽 p n →ₗ[ZMod p] 𝔽 p n)).BlockTriangular b) →
            ∑ i, A i = Set.univ) := by
  refine ⟨(p-1)*d, rfl, ?_, ?_⟩
  · exact fun _ _ b hb B hB ht => exists_stacked_columns_of_common_blocks b hb B hB ht
  · exact fun _ _ b hb A hA => sum_cubes_of_common_blocks b hb A hA

theorem zero_bound_forces_zero_dimension {n r : ℕ} (b : Fin n → Fin r)
    (hb : ∀ a, Fintype.card {j : Fin n // b j = a} ≤ 0) : n = 0 := by
  by_contra hn
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have pos : 0 < Fintype.card {j : Fin n // b j = b i} := Fintype.card_pos_iff.mpr ⟨⟨i, rfl⟩⟩
  exact (Nat.not_lt_of_ge (hb (b i))) pos

private def cycle : Fin 3 → Fin 3 := ![1,2,0]
private def cycleMatrix : Matrix (Fin 3) (Fin 3) (ZMod 5) :=
  !![0,0,1; 1,0,0; 0,1,0]

theorem summand_orientation :
    (∏ i, cycleMatrix (cycle i) i) = 1 ∧ (∏ i, cycleMatrix i (cycle i)) = 0 ∧
      cycleMatrix.permanent = 1 := by decide

private def permZero : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1,1;1,-1]

theorem dense_input_has_no_common_singleton_classifier {r : ℕ} (b : Fin 2 → Fin r)
    (hb : ∀ a, Fintype.card {j : Fin 2 // b j = a} ≤ 1) : ¬ permZero.BlockTriangular b := by
  intro h
  have zeroOne : permZero 0 1 ≠ 0 := by decide
  have oneZero : permZero 1 0 ≠ 0 := by decide
  have h01 : b 0 = b 1 := le_antisymm
    (le_of_not_gt fun hgt => zeroOne (h hgt)) (le_of_not_gt fun hgt => oneZero (h hgt))
  let embed : Fin 2 ↪ {j : Fin 2 // b j = b 0} :=
    ⟨fun i => ⟨i, by fin_cases i <;> simp [h01]⟩, fun _ _ he => congrArg Subtype.val he⟩
  have he := Fintype.card_le_of_embedding embed
  rw [Fintype.card_fin] at he
  exact (by decide : ¬ 2 ≤ 1) (he.trans (hb (b 0)))

theorem repeated_column_values_with_distinct_occurrences :
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) (ZMod 3) := fun _ => 1
    (B 0 0 0 = B 1 0 0) ∧ ((0,0) : Fin 2 × Fin 1) ≠ (1,0) ∧
      (Matrix.of fun u v : Fin 2 × Fin 1 => B v.1 u.2 v.2).permanent = 2 := by decide

#print axioms uniform_budget
#print axioms zero_bound_forces_zero_dimension
#print axioms summand_orientation
#print axioms dense_input_has_no_common_singleton_classifier
#print axioms repeated_column_values_with_distinct_occurrences
end Green26Independent
