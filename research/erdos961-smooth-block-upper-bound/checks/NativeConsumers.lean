import Controls

/-! Independent consumers of the native floor bound, the least length, and uniform thresholds. -/

open Filter
open Erdos961Gap

namespace Review961

theorem literalFloor :
    ∀ᶠ k : ℕ in atTop,
      Erdos961.Erdos961Prop k ⌊(11 / (4 : ℝ)) * (k : ℝ) / Real.log k⌋₊ :=
  native_smooth_block_bound

theorem thresholdBeforeEndpoint :
    ∃ K : ℕ, ∀ k ≥ K, ∀ m ≥ k + 1,
      ∃ i ∈ Set.Ico m (m + ⌊(11 / (4 : ℝ)) * (k : ℝ) / Real.log k⌋₊),
        ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ i := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp literalFloor
  refine ⟨K, fun k hk m hm => ?_⟩
  obtain ⟨i, hi, hbad⟩ := hK k hk m hm
  rw [Nat.mem_smoothNumbers'] at hbad
  push Not at hbad
  obtain ⟨p, hp, hdiv, hkp⟩ := hbad
  exact ⟨i, hi, p, hp, by omega, hdiv⟩

theorem attainedMinimum :
    ∀ᶠ k : ℕ in atTop,
      IsLeast {t : ℕ | Erdos961.Erdos961Prop k t} (sInf {t : ℕ | Erdos961.Erdos961Prop k t}) ∧
      (sInf {t : ℕ | Erdos961.Erdos961Prop k t} : ℕ) < (3 : ℝ) * k / Real.log k := by
  filter_upwards [literalFloor, minimalLength_lt_three] with k hk hlt
  exact ⟨⟨Nat.sInf_mem ⟨_, hk⟩, fun _ ht => Nat.sInf_le ht⟩, hlt⟩

theorem sieveThresholdBeforeLocation :
    ∃ H : ℝ, ∀ h ≥ H, ∀ x ≥ (0 : ℝ),
      ((primesRealIoc x (x + h)).card : ℝ) ≤ 5 * h / Real.log h :=
  eventually_atTop.mp primeCount_realIoc_eventual

theorem pointwiseDoesNotGiveUniform :
    (∀ u : ℕ, ∀ᶠ k : ℕ in atTop, u ≤ k) ∧
    ¬ (∀ᶠ k : ℕ in atTop, ∀ u ≥ k, u ≤ k) := by
  refine ⟨fun u => eventually_ge_atTop u, ?_⟩
  rintro h
  obtain ⟨K, hK⟩ := eventually_atTop.mp h
  have := hK K le_rfl (K+1) (by omega)
  omega

/-- Direct polynomial lower rate suffices simultaneously for every indicated window. -/
theorem allWindowThresholds (H : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ u ≥ k, (u : ℝ) ≤ (k : ℝ) ^ (5 / 3 : ℝ) →
      ∀ j ∈ divisorIndices k u (blockLength k), H ≤ (blockLength k : ℝ) / j := by
  let A := max 1 H
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have slow := (isLittleO_log_rpow_atTop (r := 1 / 12) (by norm_num)).bound (by norm_num : (0:ℝ) < 1)
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually slow, grow.eventually_ge_atTop (2*A),
    blockLength_bounds, eventually_gt_atTop (1:ℕ)] with k hs hg hb hk
  intro u hku hu j hj
  let t := blockLength k
  have hk0 : (0:ℝ) < k := by positivity
  have ht0 : 0 < t := hb.2.1
  have ht : (0:ℝ) < t := by exact_mod_cast ht0
  have hlog := hb.1
  have hslow : Real.log (k:ℝ) ≤ (k:ℝ) ^ (1/12:ℝ) := by
    simpa only [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (Real.rpow_nonneg hk0.le _), one_mul] using hs
  have hkt : (k:ℝ) ≤ t * Real.log k := by
    have := (div_le_iff₀ hlog).mp hb.2.2.2.1
    change 27 / 10 * (k:ℝ) ≤ t * Real.log k at this
    linarith
  have htbig : (k:ℝ) ^ (11/12:ℝ) ≤ t := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hk0 (1/12:ℝ))
    rw [← Real.rpow_add hk0, show (11/12:ℝ) + 1/12 = 1 by norm_num, Real.rpow_one]
    exact hkt.trans (mul_le_mul_of_nonneg_left hslow ht.le)
  have ht2 : (k:ℝ) ^ (11/6:ℝ) ≤ (t:ℝ)^2 := by
    calc
      _ = ((k:ℝ) ^ (11/12:ℝ))^2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hk0.le _) htbig _
  have hjnat := (Finset.mem_Ioc.mp hj)
  have hj0 : 0 < j := (Nat.zero_le _).trans_lt hjnat.1
  have hjr : (0:ℝ) < j := by exact_mod_cast hj0
  have hjt : (j:ℝ) * t ≤ (u:ℝ) + t := by
    exact_mod_cast (Nat.le_div_iff_mul_le ht0).mp hjnat.2
  have htu : (t:ℝ) ≤ u := by exact_mod_cast hb.2.2.1.trans hku
  have hscale : A * (2 * (k:ℝ) ^ (5/3:ℝ)) ≤ (t:ℝ)^2 := by
    calc
      _ = (2*A) * (k:ℝ) ^ (5/3:ℝ) := by ring
      _ ≤ (k:ℝ) ^ (1/6:ℝ) * (k:ℝ) ^ (5/3:ℝ) := mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hk0.le _)
      _ = (k:ℝ) ^ (11/6:ℝ) := by rw [← Real.rpow_add hk0]; norm_num
      _ ≤ _ := ht2
  apply (le_max_right 1 H).trans
  apply (le_div_iff₀ hjr).mpr
  apply le_of_mul_le_mul_right _ ht
  calc
    A * j * t = A * (j * t) := mul_assoc _ _ _
    _ ≤ A * (2 * (k:ℝ) ^ (5/3:ℝ)) := mul_le_mul_of_nonneg_left (by linarith only [hjt, htu, hu]) hA.le
    _ ≤ (t:ℝ)^2 := hscale
    _ = (t:ℝ) * t := pow_two _

#print axioms literalFloor
#print axioms thresholdBeforeEndpoint
#print axioms attainedMinimum
#print axioms sieveThresholdBeforeLocation
#print axioms allWindowThresholds
#print axioms pointwiseDoesNotGiveUniform

end Review961
