import Green26Structured

/-! Boundary checks for the checked block selection theorem and its cube consumer. -/

namespace Green26BoundaryControls

open Green26BlockPermanent
open scoped Pointwise

private def cancellationMatrix : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, 1; 1, -1]

theorem cancellation_without_triangular_support :
    cancellationMatrix.det ≠ 0 ∧ cancellationMatrix.permanent = 0 ∧
      cancellationMatrix 0 0 * cancellationMatrix 1 1 ≠ 0 ∧
      ¬ cancellationMatrix.BlockTriangular id := by decide

theorem empty_matrix_and_budget (p : ℕ) [Fact p.Prime]
    (B : Fin 0 → Matrix (Fin 0) (Fin 0) (ZMod p)) :
    ∃ σ : Fin (p - 1) × Fin 0 ↪ Fin 0 × Fin 0,
      (Matrix.of fun u v : Fin (p - 1) × Fin 0 =>
        B (σ v).1 u.2 (σ v).2).permanent ≠ 0 :=
  exists_stacked_columns_of_common_blocks (p := p) (d := 0) (r := 0) id
    (fun i => Fin.elim0 i) B (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

theorem empty_cube_family (p : ℕ) [Fact p.Prime] (A : Fin 0 → Set (𝔽 p 0)) :
    ∑ i, A i = Set.univ :=
  sum_cubes_of_common_blocks (p := p) (d := 0) (r := 0) id
    (fun i => Fin.elim0 i) A (fun i => Fin.elim0 i)

/-- A single block tests the case where the dimension can be smaller than the budget parameter. -/
theorem one_block_below_bound {p n d : ℕ} [Fact p.Prime] (hnd : n ≤ d)
    (B : Fin ((p - 1) * d) → Matrix (Fin n) (Fin n) (ZMod p))
    (hB : ∀ i, IsUnit (B i).det) :
    ∃ σ : Fin (p - 1) × Fin n ↪ Fin ((p - 1) * d) × Fin n,
      (Matrix.of fun u v : Fin (p - 1) × Fin n => B (σ v).1 u.2 (σ v).2).permanent ≠ 0 := by
  refine exists_stacked_columns_of_common_blocks (fun _ => (0 : Fin 1)) ?_ B hB ?_
  · intro a
    calc
      _ ≤ Fintype.card (Fin n) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = n := Fintype.card_fin n
      _ ≤ d := hnd
  · intro i u v h
    exact (lt_irrefl (0 : Fin 1) h).elim

#print axioms cancellation_without_triangular_support
#print axioms empty_matrix_and_budget
#print axioms empty_cube_family
#print axioms one_block_below_bound

end Green26BoundaryControls
