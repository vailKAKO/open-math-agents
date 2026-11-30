import FirstMoments

/-! Independent checks of the native window consumers, an occupied bin and an endpoint. -/

open Filter Finset Erdos912PrimeFirstMoment Erdos912WindowMoments
open scoped Topology

namespace Independent912

def Remaining (upper : Bool) : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ μ : ℕ → ℝ,
    μ 0 = (if upper then 2 * (1 - 1 / (M : ℝ)) else 2 * ((M : ℝ) - 1)) ∧
    (∀ k, Tendsto (windowMoment upper M (k + 1)) atTop (𝓝 (μ (k + 1)))) ∧
    Tendsto μ atTop (𝓝 0)

theorem insert_first {upper : Bool} (h : Remaining upper) : WindowMomentLimits upper := by
  intro M hM
  obtain ⟨μ, h0, hs, hdec⟩ := h M hM
  refine ⟨μ, ?_, hdec⟩
  intro k
  cases k with
  | zero =>
    rw [h0]
    cases upper
    · exact tendsto_lower_first_moment M hM
    · exact tendsto_upper_first_moment M hM
  | succ k => exact hs k

theorem nativeLower (h : Remaining false) : OMA.R_Erdos912_erdos_912_R2_H2_R1.H1 :=
  lower_of_moments (insert_first h)

theorem nativeUpper (h : Remaining true) : OMA.R_Erdos912_erdos_912_R2_H2_R1.H2 :=
  upper_of_moments (insert_first h)

theorem one_both_windows (k n : ℕ) : windowMoment false 1 k n = 0 ∧ windowMoment true 1 k n = 0 :=
  ⟨windowMoment_one false k n, windowMoment_one true k n⟩

private theorem scale14 : 2 < scale 14 ∧ scale 14 < 3 := by
  have h2 : Real.exp 2 = (Real.exp 1)^2 := by
    simp
  have h3 : Real.exp 3 = (Real.exp 1)^3 := by
    simp
  have el : (5/2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have eu : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have lower : 2 < Real.log 14 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by
    rw [h2]; exact ((sq_lt_sq₀ (Real.exp_pos _).le (by norm_num)).mpr eu).trans (by norm_num))
  have upper : Real.log 14 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by
    rw [h3]; exact (show (14:ℝ) < (5/2)^3 by norm_num).trans
      (pow_lt_pow_left₀ el (by norm_num) (by decide)))
  have hpos : 0 < Real.log 14 := by linarith
  have yl : (4:ℝ) < 14 / Real.log 14 := (lt_div_iff₀ hpos).mpr (by linarith)
  have yu : (14:ℝ) / Real.log 14 < 9 := (div_lt_iff₀ hpos).mpr (by linarith)
  have hr : 0 ≤ (14:ℝ) / Real.log 14 := (by positivity)
  have hsq := Real.sq_sqrt hr
  have hy := Real.sqrt_nonneg ((14:ℝ) / Real.log 14)
  change 2 < Real.sqrt ((14:ℝ) / Real.log 14) ∧ Real.sqrt ((14:ℝ) / Real.log 14) < 3
  constructor <;> nlinarith

theorem collision_window : window false 2 14 = {2} := by
  ext j
  simp only [window, mem_filter, mem_range, inWindow, Bool.false_eq_true, if_false, mem_singleton]
  obtain ⟨hy, hy'⟩ := scale14
  constructor
  · rintro ⟨_, hlo, hhi⟩
    have hlow : 1 < (j : ℝ) := by linarith
    have hupp : (j : ℝ) < 3 := lt_of_le_of_lt hhi hy'
    have h1 : 1 < j := by exact_mod_cast hlow
    have h2 : j < 3 := by exact_mod_cast hupp
    omega
  · rintro rfl
    norm_num
    constructor <;> linarith

theorem collision : primeFibre 14 2 = {5,7} ∧
    ((window false 2 14).filter (fun j => 0 < primeMultiplicity 14 j)).card = 1 ∧
    (binomialMoment (window false 2 14) (primeMultiplicity 14) 0 = 2 ∧
     binomialMoment (window false 2 14) (primeMultiplicity 14) 1 = 1) := by
  have hf : primeFibre 14 2 = {5,7} := by decide +kernel
  have hm : primeMultiplicity 14 2 = 2 := by decide +kernel
  rw [collision_window]
  exact ⟨hf, by simp [Finset.filter_singleton, hm], by simp [binomialMoment, hm], by simp [binomialMoment, hm]⟩

theorem strict_square : 7 ∉ primeFibre 49 7 ∧ 11 ∈ primeFibre 49 4 ∧ 7 ∈ primeFibre 48 6 := by
  decide +kernel

theorem m2_excludes_vanishing : ¬ Tendsto (windowMoment false 2 1) atTop (𝓝 0) := by
  intro h
  have hlow := lower_second_moment_eventually 2 (by decide) 1 (by norm_num)
  have hup := h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  apply Filter.Eventually.exists (hlow.and hup) |>.elim
  intro n hn
  norm_num at hn
  linarith [hn.1, hn.2]

#print axioms E912Endpoint.tendsto_primeCounting_endpoint_div_y
#print axioms Erdos912PrimeFirstMoment.first_moment_raw_eq
#print axioms Erdos912PrimeFirstMoment.tendsto_first_moment_between
#print axioms Erdos912PrimeFirstMoment.tendsto_lower_first_moment
#print axioms Erdos912PrimeFirstMoment.tendsto_upper_first_moment
#print axioms Erdos912PrimeFirstMoment.lower_second_moment_eventually
#print axioms Erdos912WindowMoments.window_of_moments
#print axioms Erdos912WindowMoments.parent_of_moments
#print axioms nativeLower
#print axioms nativeUpper
#print axioms one_both_windows
#print axioms collision
#print axioms strict_square
#print axioms m2_excludes_vanishing

end Independent912
