import ReviewedMoments
import Batteries.Tactic.OpenPrivate

/-! Exact conditional consumers, quotient multiplicity, and endpoint tests. -/

open Finset Filter Erdos912WindowMoments
open scoped Topology

namespace IndependentE912

example : (type_of% @lower_of_moments) =
    (WindowMomentLimits false → OMA.R_Erdos912_erdos_912_R2_H2_R1.H1) := rfl

example : (type_of% @upper_of_moments) =
    (WindowMomentLimits true → OMA.R_Erdos912_erdos_912_R2_H2_R1.H2) := rfl

example : (type_of% @parent_of_moments) =
    (WindowMomentLimits false → WindowMomentLimits true → OMA.R_Erdos912_erdos_912_R2.H2) := rfl

example (upper : Bool) : WindowMomentLimits upper =
    (∀ M : ℕ, 1 ≤ M → ∃ μ : ℕ → ℝ,
      (∀ k, Tendsto (windowMoment upper M k) atTop (𝓝 (μ k))) ∧ Tendsto μ atTop (𝓝 0)) :=
  rfl

theorem originalWithPositiveLower
    (positiveLower : OMA.R_Erdos912_erdos_912_R2.H1)
    (lower : WindowMomentLimits false) (upper : WindowMomentLimits true) :
    type_of% @Erdos912.erdos_912 :=
  OMA.R_Erdos912_erdos_912_R2.main positiveLower (parent_of_moments lower upper)

open private Erdos912WindowMoments.bins from ReviewedMoments

theorem duplicateWitnesses :
    primeFibre 14 2 = {5, 7} ∧ primeMultiplicity 14 2 = 2 ∧
      Erdos912WindowMoments.bins 14 = {1, 2} := by
  decide +kernel

theorem squareAndReciprocalEndpoints :
    11 ∈ primeFibre 120 10 ∧ 11 ∉ primeFibre 121 11 ∧
    11 ∈ primeFibre 77 7 ∧ 11 ∉ primeFibre 77 6 := by
  decide +kernel

theorem saturatedInterval :
    primeMultiplicity 49 8 = 0 ∧
    Nat.primeCounting (49 / 8) < Nat.primeCounting (max (Nat.sqrt 49) (49 / 9)) := by
  decide +kernel

theorem collapsedWindow (upper : Bool) (n : ℕ) : window upper 1 n = ∅ := by
  classical
  ext j
  constructor
  · intro h
    simp only [window, mem_filter] at h
    have both : Erdos912WindowMoments.scale n < (j : ℝ) ∧
        (j : ℝ) ≤ Erdos912WindowMoments.scale n := by
      cases upper <;> simpa [inWindow] using h.2
    exact ((not_lt_of_ge both.2) both.1).elim
  · simp

theorem remainderPastMultiplicity (d K : ℕ) (bounded : d ≤ K) :
    (if 0 < d then (1 : ℝ) else 0) -
      ∑ k ∈ range K, (-1 : ℝ) ^ k * (d.choose (k + 1) : ℝ) = 0 := by
  have h := binomial_remainder d K
  rw [Nat.choose_eq_zero_of_lt (show d < K + 1 by omega), Nat.cast_zero] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

#print axioms binomial_remainder
#print axioms occupied_remainder
#print axioms scaled_occupied_remainder
#print axioms tendsto_occupied_of_moments
#print axioms primeFibre_eq
#print axioms primeMultiplicity_eq
#print axioms window_of_moments
#print axioms lower_of_moments
#print axioms upper_of_moments
#print axioms parent_of_moments
#print axioms originalWithPositiveLower
#print axioms fibre_boundary_controls
#print axioms first_two_moments_control
#print axioms duplicateWitnesses
#print axioms squareAndReciprocalEndpoints
#print axioms saturatedInterval
#print axioms collapsedWindow
#print axioms remainderPastMultiplicity

end IndependentE912
