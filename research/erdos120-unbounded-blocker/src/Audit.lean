import Erdos120R3Obstruction

/-! Exact imported consumer and boundary checks for the R3.H2 obstruction. -/

namespace Erdos120R3Audit

open Erdos120R3Obstruction MeasureTheory Set

theorem exact_negation : ¬ OMA.R_Erdos120_erdos_120_R3.H2 :=
  not_registered_H2

theorem original_scope : pattern.Infinite ∧ Erdos120.Erdos120For pattern :=
  ⟨pattern_infinite, original_at_pattern⟩

theorem repaired_consumer (bounded : BoundedBlockers) : type_of% @Erdos120.erdos_120 :=
  original_of_bounded_blockers bounded

/-- The same slope defeats every finite probe set, with all the stage-two guards. -/
theorem stage_two (U : Set ℝ) (hU : volume U < 1) :
    ∃ a b : ℝ, 1 ≤ (2 : ℕ) * |a| ∧ |a| ≤ 2 ∧ |b| ≤ 2 ∧
      ∀ F : Finset ℝ, (F : Set ℝ) ⊆ pattern →
        ∀ x ∈ F, a * x + b ∉ U := by
  obtain ⟨a, ha, hmiss⟩ := exists_missed_dilation U (hU.trans (by norm_num))
  have hap : 0 ≤ a := zero_le_one.trans ha.1
  refine ⟨a, 0, ?_, ?_, by norm_num, fun F hF x hx => ?_⟩
  · simp only [Nat.cast_ofNat, abs_of_nonneg hap]
    linarith [ha.1]
  · simpa only [abs_of_nonneg hap] using ha.2
  · simpa only [add_zero] using hmiss x (hF hx)

/-- Stage zero has no admissible pair of parameters. -/
theorem stage_zero (A : Set ℝ) :
    ∃ F : Finset ℝ, (F : Set ℝ) ⊆ A ∧ ∀ a b : ℝ,
      1 ≤ (0 : ℕ) * |a| → |a| ≤ 0 → |b| ≤ 0 → ∃ x ∈ F, a * x + b ∈ (∅ : Set ℝ) := by
  refine ⟨∅, by simp, ?_⟩
  intro a b ha
  norm_num at ha

/-- With a larger open hole one probe hits the entire test slope interval. -/
theorem large_hole :
    ∃ F : Finset ℝ, (F : Set ℝ) ⊆ pattern ∧
      ∀ a ∈ Icc (1 : ℝ) 2, ∃ x ∈ F, a * x ∈ Ioo (0 : ℝ) 9 := by
  classical
  have hmem : (4 : ℝ) ∈ pattern := by
    refine ⟨0, ?_⟩
    change 4 * (2 : ℝ) ^ (0 : ℕ) = 4
    norm_num
  refine ⟨{4}, by simpa using hmem, ?_⟩
  intro a ha
  exact ⟨4, by simp, by constructor <;> linarith [ha.1, ha.2]⟩

end Erdos120R3Audit

#print axioms Erdos120R3Obstruction.pattern
#print axioms Erdos120R3Obstruction.pattern_infinite
#print axioms Erdos120R3Obstruction.bad_slopes_volume_le
#print axioms Erdos120R3Obstruction.exists_missed_dilation
#print axioms Erdos120R3Obstruction.not_registered_H2
#print axioms Erdos120R3Obstruction.original_of_unbounded
#print axioms Erdos120R3Obstruction.pattern_unbounded
#print axioms Erdos120R3Obstruction.original_at_pattern
#print axioms Erdos120R3Obstruction.finite_stage_of_pointwise
#print axioms Erdos120R3Obstruction.BoundedBlockers
#print axioms Erdos120R3Obstruction.original_of_bounded_blockers
#print axioms Erdos120R3Audit.exact_negation
#print axioms Erdos120R3Audit.original_scope
#print axioms Erdos120R3Audit.repaired_consumer
#print axioms Erdos120R3Audit.stage_two
#print axioms Erdos120R3Audit.stage_zero
#print axioms Erdos120R3Audit.large_hole
