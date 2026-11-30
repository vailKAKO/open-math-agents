import Exact1070Consumer
import SnailCertificate

/-! The numerical upper bound for the exact Erdős 1070(i) normalized sequence. -/

namespace Unit08.Erdos1070

open Filter SimpleGraph
open scoped Topology

/-- The normalized extremal independence number converges, with the Dúcz–Varga upper bound. -/
theorem normalized_limit_upper :
    ∃ L : ℝ, Tendsto (fun n : ℕ ↦ (_root_.Erdos1070.f n : ℝ) / n) atTop (𝓝 L) ∧
      0 ≤ L ∧ L ≤ 1000000018 / 4000716307 := by
  exact normalized_limit_of_certificate snailCertificate

/-- In particular the requested asymptotic constant cannot be one quarter. -/
theorem not_tendsto_quarter :
    ¬ Tendsto (fun n : ℕ ↦ (_root_.Erdos1070.f n : ℝ) / n) atTop (𝓝 (1 / 4 : ℝ)) := by
  rintro h
  obtain ⟨L, hL, _, hupper⟩ := normalized_limit_upper
  rw [tendsto_nhds_unique hL h] at hupper
  norm_num at hupper

/-- Every larger coefficient is an eventual upper bound for the finite extremal ratio. -/
theorem eventually_lt_of_ratio_lt {c : ℝ} (hc : 1000000018 / 4000716307 < c) :
    ∀ᶠ n : ℕ in atTop, (_root_.Erdos1070.f n : ℝ) / n < c := by
  obtain ⟨L, hL, _, hupper⟩ := normalized_limit_upper
  exact hL.eventually (gt_mem_nhds (hupper.trans_lt hc))

/-- Above the certified bound, extremal configurations of every sufficiently large size
realize a strictly smaller independence ratio. -/
theorem eventually_exists_configuration_lt {c : ℝ} (hc : 1000000018 / 4000716307 < c) :
    ∀ᶠ n : ℕ in atTop, ∃ X : Finset (EuclideanSpace ℝ (Fin 2)), X.card = n ∧
      ((UnitDistancePlaneGraph (X : Set _)).indepNum : ℝ) / n < c := by
  filter_upwards [eventually_lt_of_ratio_lt hc] with n hn
  obtain ⟨X, hcard, hX⟩ := OMA.E1070H2.attained n
  refine ⟨X, hcard, ?_⟩
  exact lt_of_le_of_lt
    (div_le_div_of_nonneg_right (by exact_mod_cast hX) (Nat.cast_nonneg n)) hn

end Unit08.Erdos1070

#print axioms Unit08.Erdos1070.normalized_limit_upper
#print axioms Unit08.Erdos1070.not_tendsto_quarter
#print axioms Unit08.Erdos1070.eventually_lt_of_ratio_lt
#print axioms Unit08.Erdos1070.eventually_exists_configuration_lt
