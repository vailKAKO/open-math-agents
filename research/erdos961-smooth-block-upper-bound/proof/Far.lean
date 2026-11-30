import Near

/-! The far-endpoint binomial comparison with an eventual upper prime-count estimate. -/

open Finset Filter
open scoped Topology Asymptotics

namespace Erdos961Gap

theorem theta_eventually_upper : ∀ᶠ k : ℕ in atTop,
    Chebyshev.theta k ≤ (101 / (100 : ℝ)) * k := by
  obtain ⟨C, hC, hθ⟩ := Erdos1100H1Proof.zR Erdos1100H1Proof.zm
  filter_upwards [log_nat_tendsto.eventually_ge_atTop (100 * (C + 1)),
    eventually_ge_atTop (2 : ℕ)] with k hlarge hk
  have hℓ : 1 ≤ Real.log (k : ℝ) := by linarith
  have hpow : Real.log (k : ℝ) ≤ Real.log (k : ℝ) ^ 10 := by
    simpa only [pow_one] using pow_le_pow_right₀ hℓ (by decide : 1 ≤ (10 : ℕ))
  have hc : C / Real.log (k : ℝ) ^ 10 ≤ 1 / 100 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hpos : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ht := (abs_le.mp (hθ k (by exact_mod_cast hk))).2
  rw [mul_comm C (k : ℝ), mul_div_assoc] at ht
  linarith [mul_le_mul_of_nonneg_left hc hpos]

theorem primeCount_eventually_upper : ∀ᶠ k : ℕ in atTop,
    ((Nat.primesLE k).card : ℝ) ≤ (21 / (20 : ℝ)) * k / Real.log k := by
  have hlo := (isLittleO_log_rpow_atTop (r := 1 / 100) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 100 by norm_num)
  have hlon := tendsto_natCast_atTop_atTop.eventually hlo
  filter_upwards [hlon, theta_eventually_upper, eventually_gt_atTop (1 : ℕ)] with k hslow hθ hk
  have hkR : 0 < (k : ℝ) := by positivity
  have hlog : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
  change ‖Real.log (k : ℝ)‖ ≤ 1 / 100 * ‖(k : ℝ) ^ (1 / 100 : ℝ)‖ at hslow
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (by positivity)] at hslow
  let x : ℝ := (k : ℝ) ^ (99 / 100 : ℝ)
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hxsmall : x ≤ (1 / (100 : ℝ)) * k / Real.log k := by
    apply (le_div_iff₀ hlog).2
    calc
      x * Real.log k ≤ x * (1 / 100 * (k : ℝ) ^ (1 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_left hslow hx0.le
      _ = (1 / (100 : ℝ)) * k := by
        dsimp [x]
        rw [← mul_left_comm, ← Real.rpow_add hkR, show 99 / 100 + 1 / 100 = (1 : ℝ) by norm_num,
          Real.rpow_one]
  let P := Nat.primesLE k
  let small := P.filter fun p : ℕ => (p : ℝ) ≤ x
  let large := P.filter fun p : ℕ => ¬ (p : ℝ) ≤ x
  have hci : small.card + large.card = P.card := card_filter_add_card_filter_not (s := P) _
  have hcsmall : (small.card : ℝ) ≤ x := by
    have hsubset : small ⊆ Icc 1 ⌊x⌋₊ := by
      intro p hp
      have h := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp h.1).2.pos, Nat.le_floor h.2⟩
    have hc := card_le_card hsubset
    rw [Nat.card_Icc] at hc
    have hc' : small.card ≤ ⌊x⌋₊ := hc.trans (by omega)
    exact (by exact_mod_cast hc' : (small.card : ℝ) ≤ (⌊x⌋₊ : ℕ)).trans (Nat.floor_le hx0.le)
  have hclarge : (large.card : ℝ) * (99 / 100 * Real.log k) ≤ Chebyshev.theta k := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    calc
      _ = ∑ _p ∈ large, (99 / 100 * Real.log (k : ℝ)) := by simp
      _ ≤ ∑ p ∈ large, Real.log (p : ℝ) := by
        apply sum_le_sum
        intro p hp
        have h := mem_filter.mp hp
        have hl := Real.log_le_log hx0 (lt_of_not_ge h.2).le
        rwa [show Real.log x = (99 / 100) * Real.log (k : ℝ) from Real.log_rpow hkR _] at hl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos)
  have hlarge : (large.card : ℝ) ≤ (101 / (99 : ℝ)) * k / Real.log k := by
    apply (le_div_iff₀ hlog).2
    linarith only [hclarge.trans hθ]
  have hc := congrArg (fun n : ℕ => (n : ℝ)) hci
  push_cast at hc
  change (P.card : ℝ) ≤ _
  rw [← hc]
  calc
    _ ≤ 1 / 100 * (k : ℝ) / Real.log k + 101 / 99 * (k : ℝ) / Real.log k :=
      add_le_add (hcsmall.trans hxsmall) hlarge
    _ = (1 / 100 + 101 / 99) * ((k : ℝ) / Real.log k) := by ring
    _ ≤ (21 / 20) * ((k : ℝ) / Real.log k) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

theorem hasLargeFactor_far : ∀ᶠ k : ℕ in atTop, ∀ u ≥ k,
    (k : ℝ) ^ (5 / 3 : ℝ) ≤ u → HasLargeFactor k u (blockLength k) := by
  filter_upwards [blockLength_bounds, primeCount_eventually_upper,
    log_nat_tendsto.eventually_ge_atTop (100 * Real.log 2), eventually_gt_atTop (1 : ℕ)]
    with k hk hpi hloglarge hk1
  intro u hku hfar
  obtain ⟨hlog, ht0, htk, ht, _⟩ := hk
  let t := blockLength k
  have hk0 : (0 : ℝ) < k := by positivity
  have hu0 : 0 < u := lt_of_lt_of_le (by omega) hku
  have huR : (0 : ℝ) < u := by positivity
  have hkuR : (k : ℝ) ≤ u := by exact_mod_cast hku
  have hloguk := Real.log_le_log hk0 hkuR
  have hlu : 0 < Real.log (u : ℝ) := hlog.trans_le hloguk
  have hlo := Real.log_le_log (Real.rpow_pos_of_pos hk0 _) hfar
  rw [Real.log_rpow hk0] at hlo
  have hlt : Real.log (t : ℝ) ≤ Real.log (k : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast htk)
  have hrlo : (2 / (5 : ℝ)) * Real.log (u : ℝ) ≤ Real.log (u : ℝ) - Real.log t := by
    linarith only [hlo, hlt]
  have hNu : (u : ℝ) + t ≤ 2 * (u : ℝ) := by
    linarith [(show (t : ℝ) ≤ u by exact_mod_cast htk.trans hku)]
  have hlogN' := Real.log_le_log (by positivity : 0 < (u : ℝ) + t) hNu
  rw [Real.log_mul (by norm_num) huR.ne'] at hlogN'
  have hlogN : Real.log ((u : ℝ) + t) ≤ (101 / (100 : ℝ)) * Real.log u := by
    linarith only [hlogN', hloglarge, hloguk]
  apply hasLargeFactor_of_binomial_logs hu0 ht0
  have hNnonneg : 0 ≤ Real.log ((u : ℝ) + t) := Real.log_nonneg
    ((show (1 : ℝ) ≤ u by exact_mod_cast hu0).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg t)))
  have hpipos : 0 ≤ (21 / (20 : ℝ)) * k / Real.log k := by positivity
  have hmargin : (2121 / (2000 : ℝ)) * ((k : ℝ) / Real.log k * Real.log u) <
      (27 / (25 : ℝ)) * ((k : ℝ) / Real.log k * Real.log u) :=
    mul_lt_mul_of_pos_right (show (2121 / (2000 : ℝ)) < 27 / 25 by norm_num) (by positivity)
  calc
    _ ≤ (21 / 20 * k / Real.log k) * (101 / 100 * Real.log u) :=
      mul_le_mul hpi hlogN hNnonneg hpipos
    _ = (2121 / 2000) * ((k : ℝ) / Real.log k * Real.log u) := by ring
    _ < (27 / 25) * ((k : ℝ) / Real.log k * Real.log u) := hmargin
    _ = (27 / 10 * k / Real.log k) * (2 / 5 * Real.log u) := by ring
    _ ≤ _ := mul_le_mul ht hrlo (by positivity) (by positivity)

#print axioms theta_eventually_upper
#print axioms primeCount_eventually_upper
#print axioms hasLargeFactor_far

end Erdos961Gap
