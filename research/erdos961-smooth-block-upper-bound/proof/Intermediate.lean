import Far
import IntermediateCount

/-! Close the two intermediate endpoint windows using the prime upper sieve. -/

open Finset Filter
open scoped Asymptotics Topology

namespace Erdos961Gap

theorem blockLength_tendsto : Tendsto blockLength atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [blockLength_bounds, ratio_tendsto.eventually_ge_atTop (a : ℝ)] with k hk hratio
  have hlog := hk.1
  have hlen := hk.2.2.2.1
  have hle : (k : ℝ) / Real.log k ≤ (blockLength k : ℝ) := by
    apply le_trans _ hlen
    exact div_le_div_of_nonneg_right (by
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith) hlog.le
  exact_mod_cast hratio.trans hle

private theorem interval_log_lower {k u t j : ℕ} (ht : 0 < t) (hj : j ∈ divisorIndices k u t) :
    2 * Real.log (t : ℝ) - Real.log ((u : ℝ) + t) ≤ Real.log ((t : ℝ) / j) := by
  obtain ⟨hl, hr⟩ := mem_Ioc.mp hj
  have hj0 : 0 < j := (Nat.zero_le (u / k)).trans_lt hl
  have hjR : 0 < (j : ℝ) := by exact_mod_cast hj0
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have hjt : j * t ≤ u + t := (Nat.le_div_iff_mul_le ht).1 hr
  have h := Real.log_le_log (mul_pos hjR htR) (show (j : ℝ) * t ≤ (u : ℝ) + t by
    exact_mod_cast hjt)
  rw [Real.log_mul hjR.ne' htR.ne'] at h
  rw [Real.log_div htR.ne' hjR.ne']
  linarith only [h]

theorem hasLargeFactor_intermediate : ∀ᶠ k : ℕ in atTop, ∀ u ≥ k,
    (k : ℝ) * Real.log (k : ℝ) ^ 8 ≤ u → (u : ℝ) ≤ (k : ℝ) ^ (5 / 3 : ℝ) →
    HasLargeFactor k u (blockLength k) := by
  obtain ⟨H₀, hSieve⟩ := eventually_atTop.mp primeCount_realIoc_eventual
  let Hmin := max 1 H₀
  have hHmin : 0 < Hmin := zero_lt_one.trans_le (le_max_left _ _)
  have hSieve' (h : ℝ) (hh : Hmin ≤ h) (x : ℝ) (hx : 0 ≤ x) :
      ((primesRealIoc x (x + h)).card : ℝ) ≤ 5 * h / Real.log h :=
    hSieve _ ((le_max_right _ _).trans hh) _ hx
  have hslow := log_nat_tendsto.eventually
    ((isLittleO_log_rpow_atTop (r := 1) one_pos).bound (show (0 : ℝ) < 1 / 1000 by norm_num))
  have hπ := blockLength_tendsto.eventually primeCount_eventually_upper
  have hloglog := Real.tendsto_log_atTop.comp log_nat_tendsto
  filter_upwards [blockLength_bounds, hπ, hslow, hloglog.eventually_ge_atTop 100,
    log_nat_tendsto.eventually_ge_atTop 1000,
    log_nat_tendsto.eventually_ge_atTop (4 * Real.log Hmin),
    eventually_gt_atTop (1 : ℕ)] with k hk hπ hs hl₀ hL₀ hLH hk₁
  intro u hku hmid huhi
  let L := Real.log (k : ℝ)
  let l := Real.log L
  let t := blockLength k
  obtain ⟨hL, ht0, htk, htLower, htUpper⟩ := hk
  have hL0 : 0 < L := hL
  have hl : 100 ≤ l := hl₀
  have hLbig : 1000 ≤ L := hL₀
  have hlpos : 0 < l := by linarith
  have hsmall : l ≤ (1 / (1000 : ℝ)) * L := by
    change ‖l‖ ≤ (1 / (1000 : ℝ)) * ‖L ^ (1 : ℝ)‖ at hs
    simpa only [Real.rpow_one, Real.norm_of_nonneg hlpos.le,
      Real.norm_of_nonneg hL0.le] using hs
  have hkR : 0 < (k : ℝ) := by positivity
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht0
  have hu0 : 0 < u := by omega
  have huR : 0 < (u : ℝ) := by exact_mod_cast hu0
  have htu : (t : ℝ) ≤ u := by exact_mod_cast htk.trans hku
  have htMin : (k : ℝ) / L ≤ t := by
    apply le_trans _ htLower
    exact div_le_div_of_nonneg_right (by
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith) hL0.le
  have hlogt : L - l ≤ Real.log (t : ℝ) := by
    have h := Real.log_le_log (div_pos hkR hL0) htMin
    rwa [Real.log_div hkR.ne' hL0.ne'] at h
  have hlogtPos : 0 < Real.log (t : ℝ) := by linarith only [hlogt, hsmall, hL0]
  have hlogtUpper : Real.log (t : ℝ) ≤ L - l + Real.log 3 := by
    have h := Real.log_le_log htR htUpper.le
    rw [Real.log_div (by positivity) hL0.ne', Real.log_mul (by norm_num) hkR.ne'] at h
    linarith
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    calc
      _ ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = _ := by norm_num
  have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
    calc
      _ ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = _ := by norm_num
  have hlog2Small : Real.log (2 : ℝ) ≤ (1 / (1000 : ℝ)) * L := by
    linarith only [hlog2, hLbig]
  have hLogN (b : ℝ) (hUb : (u : ℝ) ≤ (k : ℝ)^b) :
      Real.log ((u : ℝ) + t) ≤ Real.log 2 + b * L := by
    have h := Real.log_le_log (by positivity : 0 < (u : ℝ) + t)
      (show (u : ℝ) + t ≤ 2 * (k : ℝ)^b by linarith only [htu, hUb])
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hkR _).ne',
      Real.log_rpow hkR] at h
  have hlogN0 : 0 ≤ Real.log ((u : ℝ) + t) :=
    Real.log_nonneg ((show (1 : ℝ) ≤ u by exact_mod_cast hu0).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg t)))
  have hπt : ((Nat.primesLE t).card : ℝ) ≤ 2 * (t : ℝ) / L := by
    apply hπ.trans
    apply (div_le_div_iff₀ hlogtPos hL0).mpr
    have h := mul_le_mul_of_nonneg_right
      (show (21 / (20 : ℝ)) * L ≤ 2 * Real.log (t : ℝ) by
        linarith only [hlogt, hsmall, hL0]) htR.le
    nlinarith only [h]
  have hHarm : 1 + Real.log (2 * (k : ℝ) / t) ≤ l + 2 := by
    have hz : 2 * (k : ℝ) / t ≤ 2 * L := by
      apply (div_le_iff₀ htR).mpr
      have hm := (div_le_iff₀ hL0).mp htMin
      nlinarith only [hm]
    have hf := Real.log_le_log (by positivity : 0 < 2 * (k : ℝ) / t) hz
    rw [Real.log_mul (by norm_num) hL0.ne'] at hf
    linarith only [hf, hlog2]
  by_contra hn
  have chooseCount (b q : ℝ) (hUb : (u : ℝ) ≤ (k : ℝ)^b)
      (hq : (1 / (4 : ℝ)) ≤ q) (hbq : b + q ≤ 199 / 100) :
      (#((u + t).choose t).primeFactors : ℝ) ≤
        ((2 + (5 / q) * (l + 2)) * (t : ℝ)) / L := by
    have hq0 : 0 < q := by linarith
    have hshort (j : ℕ) (hj : j ∈ divisorIndices k u t) :
        Hmin ≤ (t : ℝ) / j ∧ q * L ≤ Real.log ((t : ℝ) / j) := by
      have hjR : (0 : ℝ) < j := by
        exact_mod_cast (show 0 < j from (Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1)
      have hlower := interval_log_lower ht0 hj
      have hqL : q * L ≤ Real.log ((t : ℝ) / j) := by
        nlinarith only [hlower, hLogN b hUb, hlogt, hsmall, hlog2Small, hL0,
          mul_le_mul_of_nonneg_right hbq hL0.le]
      refine ⟨(Real.log_le_log_iff hHmin (div_pos htR hjR)).mp ?_, hqL⟩
      change 4 * Real.log Hmin ≤ L at hLH
      linarith only [hLH, hqL, mul_le_mul_of_nonneg_right hq hL0.le]
    have h := choose_card_le_of_uniform_windows hku ht0 htk (mul_pos hq0 hL0) hn hSieve' hshort
    calc
      _ ≤ 2 * (t : ℝ) / L + (5 * (t : ℝ) / (q * L)) * (l + 2) :=
        h.trans (add_le_add hπt (mul_le_mul_of_nonneg_left hHarm (by positivity)))
      _ = _ := by field_simp [hq0.ne', hL0.ne']
  have hbin := choose_logs_le hu0 ht0
  by_cases hsmallU : (u : ℝ) ≤ (k : ℝ) ^ (6 / 5 : ℝ)
  · have hbound := chooseCount (6 / 5) (3 / 4) hsmallU (by norm_num) (by norm_num)
    have hpCount : (#((u + t).choose t).primeFactors : ℝ) ≤ 7 * l * (t : ℝ) / L := by
      apply hbound.trans
      apply div_le_div_of_nonneg_right _ hL0.le
      exact mul_le_mul_of_nonneg_right (by linarith only [hl]) htR.le
    have hLogUpper : Real.log ((u : ℝ) + t) ≤ (5 / (4 : ℝ)) * L :=
      (hLogN _ hsmallU).trans (by linarith only [hlog2Small, hL0])
    have hLogLower : (89 / (10 : ℝ)) * l ≤ Real.log (u : ℝ) - Real.log t := by
      have h := Real.log_le_log (mul_pos hkR (pow_pos hL0 8)) hmid
      rw [Real.log_mul hkR.ne' (pow_ne_zero _ hL0.ne'), Real.log_pow] at h
      have hmidLog : L + 8 * l ≤ Real.log (u : ℝ) := by simpa [L, l] using h
      linarith only [hmidLog, hlogtUpper, hl, hlog3]
    have hU := mul_le_mul hpCount hLogUpper hlogN0
      (show 0 ≤ 7 * l * (t : ℝ) / L by positivity)
    have hLow := mul_le_mul_of_nonneg_left hLogLower htR.le
    have hgap :
        (7 * l * (t : ℝ) / L) * (5 / 4 * L) < (t : ℝ) * (89 / 10 * l) := by
      calc
        _ = (35 / (4 : ℝ)) * (l * t) := by field_simp [hL0.ne']; ring
        _ < (89 / (10 : ℝ)) * (l * t) := mul_lt_mul_of_pos_right (by norm_num) (mul_pos hlpos htR)
        _ = _ := by ring
    exact (not_lt_of_ge (hLow.trans (hbin.trans hU))) hgap
  · have hbound := chooseCount (5 / 3) (1 / 4) huhi (by norm_num) (by norm_num)
    have hpCount : (#((u + t).choose t).primeFactors : ℝ) ≤ (1 / (10 : ℝ)) * t := by
      calc
        _ ≤ ((1 / (10 : ℝ)) * L * (t : ℝ)) / L :=
          hbound.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith only [hLbig, hsmall]) htR.le) hL0.le)
        _ = _ := by field_simp [hL0.ne']
    have hLogUpper : Real.log ((u : ℝ) + t) ≤ (7 / (4 : ℝ)) * L :=
      (hLogN _ huhi).trans (by linarith only [hlog2Small, hL0])
    have hLogLower : (1 / (5 : ℝ)) * L ≤ Real.log (u : ℝ) - Real.log t := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hkR (6 / 5 : ℝ)) (le_of_not_ge hsmallU)
      rw [Real.log_rpow hkR] at h
      have h' := Real.log_le_log htR (show (t : ℝ) ≤ k by exact_mod_cast htk)
      linarith only [h, h']
    have hU := mul_le_mul hpCount hLogUpper hlogN0 (show 0 ≤ (1 / (10 : ℝ)) * t by positivity)
    have hLow := mul_le_mul_of_nonneg_left hLogLower htR.le
    have hgap :
        (1 / (10 : ℝ)) * (t : ℝ) * (7 / 4 * L) < (t : ℝ) * (1 / 5 * L) := by
      calc
        _ = (7 / (40 : ℝ)) * ((t : ℝ) * L) := by ring
        _ < (1 / (5 : ℝ)) * ((t : ℝ) * L) := mul_lt_mul_of_pos_right (by norm_num) (mul_pos htR hL0)
        _ = _ := by ring
    exact (not_lt_of_ge (hLow.trans (hbin.trans hU))) hgap

#print axioms hasLargeFactor_intermediate

end Erdos961Gap
