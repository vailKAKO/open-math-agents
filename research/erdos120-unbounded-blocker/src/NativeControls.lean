import Audit

/-! Independent tests of the literal source quantifiers and the unbounded-input distinction. -/

namespace Erdos120Review

open MeasureTheory Set Erdos120R3Obstruction

theorem literal_H2 : OMA.R_Erdos120_erdos_120_R3.H2 ↔
    ∀ A : Set ℝ, A.Infinite → ∃ U : ℕ → Set ℝ, (∀ m, IsOpen (U m)) ∧
      (∑' m, volume (U m)) < 1 ∧ ∀ m : ℕ, ∃ F : Finset ℝ, (F : Set ℝ) ⊆ A ∧
        ∀ a b : ℝ, 1 ≤ m * |a| → |a| ≤ m → |b| ≤ m →
          ∃ x ∈ F, a * x + b ∈ U m := Iff.rfl

theorem parent_from_repair : BoundedBlockers → type_of% @Erdos120.erdos_120 :=
  original_of_bounded_blockers

theorem one_slope_for_all_samples (U : Set ℝ) (hU : volume U < 2) :
    ∃ a ∈ Icc (1 : ℝ) 2, ∀ F : Finset ℝ, (F : Set ℝ) ⊆ pattern →
      ∀ x ∈ F, a * x ∉ U := by
  obtain ⟨a, ha, miss⟩ := exists_missed_dilation U hU
  exact ⟨a, ha, fun _ hF x hx => miss x (hF hx)⟩

theorem zero_scale_excluded (m : ℕ) : ¬ (1 : ℝ) ≤ m * |(0 : ℝ)| := by simp

theorem negative_stage_endpoint :
    (1 : ℝ) ≤ 2 * |(-(1/2) : ℝ)| ∧ |(-(1/2) : ℝ)| ≤ 2 ∧ |(-2 : ℝ)| ≤ 2 := by norm_num

theorem bounded_unit_interval :
    (Icc (0 : ℝ) 1).Infinite ∧ Bornology.IsBounded (Icc (0 : ℝ) 1) ∧
      (fun x : ℝ => 1 * x + 0) '' Icc (0 : ℝ) 1 ⊆ Icc 0 1 := by
  refine ⟨Icc_infinite (by norm_num), isCompact_Icc.isBounded, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa using hx

end Erdos120Review
