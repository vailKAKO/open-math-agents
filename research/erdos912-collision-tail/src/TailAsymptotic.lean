import CollisionBound
import FirstMoments

/-!
# Actual occupied upper-tail asymptotic for Erdős 912

The prime-counting endpoint retains the floor in the strict quotient cutoff.
The lower prime endpoint is exactly the native square cutoff. The PNT is
OMAPNT.tendsto_primeCounting_div, from the verified Genbox donor of FirstMoments.
Sawin's https://mathoverflow.net/a/413344 describes the short-interval regime.
-/

open Filter Finset Erdos912WindowMoments Erdos912PrimeFirstMoment
open scoped Topology

namespace Erdos912PrimeCollisionTail

private theorem reciprocalCut_nonneg (a : ℝ) (n : ℕ) : 0 ≤ reciprocalCut a n := by
  unfold reciprocalCut
  positivity

private theorem reciprocalCut_pos (a : ℝ) {n : ℕ} (hn : 0 < n) :
    0 < reciprocalCut a n := by
  unfold reciprocalCut
  positivity

private theorem quotient_gt_iff {n p : ℕ} (hp : 0 < p) {a : ℝ} (ha : 0 ≤ a) :
    a * scale n < ((n / p : ℕ) : ℝ) ↔ (p : ℝ) ≤ reciprocalCut a n := by
  have hcut : 0 ≤ a * scale n := mul_nonneg ha (Real.sqrt_nonneg _)
  have hd : (0 : ℝ) < (⌊a * scale n⌋₊ : ℝ) + 1 := by positivity
  rw [← Nat.floor_lt hcut, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hp, reciprocalCut,
    le_div_iff₀ hd, Nat.succ_eq_add_one]
  exact_mod_cast (show (⌊a * scale n⌋₊ + 1) * p ≤ n ↔ p * (⌊a * scale n⌋₊ + 1) ≤ n by
    rw [Nat.mul_comm])

/-- A strict quotient cutoff uses a closed upper prime endpoint and an open lower one. -/
theorem tailPrimes_eq (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    tailPrimes a n = Nat.primesLE ⌊reciprocalCut a n⌋₊ \ Nat.primesLE n.sqrt := by
  classical
  ext p
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · intro hp
    obtain ⟨hp', hcut⟩ := mem_filter.mp hp
    obtain ⟨_, hprime, hsq⟩ := mem_filter.mp hp'
    exact ⟨⟨Nat.le_floor ((quotient_gt_iff hprime.pos ha).mp hcut), hprime⟩,
      fun hh => (not_le_of_gt (Nat.sqrt_lt.mpr hsq)) hh.1⟩
  · rintro ⟨⟨hp, hprime⟩, hsq⟩
    have hE := (Nat.le_floor_iff (reciprocalCut_nonneg a n)).mp hp
    have hN : reciprocalCut a n ≤ (n : ℝ) := by
      unfold reciprocalCut
      exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) ⌊a * scale n⌋₊])
    have hpN : p ≤ n := by exact_mod_cast hE.trans hN
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hpN), hprime,
        Nat.sqrt_lt.mp (lt_of_not_ge (fun h => hsq ⟨h, hprime⟩))⟩,
      (quotient_gt_iff hprime.pos ha).mpr hE⟩

private noncomputable def roundRatio (a : ℝ) (n : ℕ) : ℝ :=
  ((⌊a * scale n⌋₊ : ℝ) + 1) / (a * scale n)

private theorem roundRatio_ge_one {a : ℝ} {n : ℕ} (h : 0 < a * scale n) :
    1 ≤ roundRatio a n := by
  apply (le_div_iff₀ h).mpr
  simpa only [one_mul] using (Nat.lt_floor_add_one (a * scale n)).le

private theorem tendsto_roundRatio {A : ℕ → ℝ} (hA : Tendsto A atTop atTop) :
    Tendsto (fun n => roundRatio (A n) n) atTop (𝓝 1) := by
  have hy : Tendsto scale atTop atTop := E912Endpoint.tendsto_y_atTop
  have hAY := hA.atTop_mul_atTop₀ hy
  have hU : Tendsto (fun n => 1 + 1 / (A n * scale n)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hAY.const_div_atTop 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => 1) tendsto_const_nhds hU
  · filter_upwards [hAY.eventually_gt_atTop 0] with n hn
    exact roundRatio_ge_one hn
  · filter_upwards [hAY.eventually_gt_atTop 0] with n hn
    apply (div_le_iff₀ hn).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hn.ne']
    exact add_le_add_left (Nat.floor_le hn.le) 1

private theorem scale_mul_sqrt_log {n : ℕ} (hL : 0 < Real.log n) :
    scale n * Real.sqrt (Real.log n) = Real.sqrt (n : ℝ) := by
  rw [scale, Real.sqrt_div (by positivity), div_mul_cancel₀ _ (Real.sqrt_pos.mpr hL).ne']

private theorem endpoint_mul_roundRatio {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 < n)
    (hL : 0 < Real.log n) :
    reciprocalCut a n * roundRatio a n = scale n * Real.log n / a := by
  have hy := scale_pos_of_one_lt hn
  have hd : (0 : ℝ) < (⌊a * scale n⌋₊ : ℝ) + 1 := by positivity
  calc
    _ = (n : ℝ) / (a * scale n) := by
      unfold reciprocalCut roundRatio
      field_simp [hd.ne']
    _ = _ := by
      apply (div_eq_iff (mul_pos ha hy).ne').mpr
      calc
        (n : ℝ) = scale n ^ 2 * Real.log n := (scale_sq_mul_log n hL).symm
        _ = scale n * Real.log n / a * (a * scale n) := by field_simp [ha.ne']

private theorem root_div_endpoint {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 < n)
    (hL : 0 < Real.log n) :
    Real.sqrt (n : ℝ) / reciprocalCut a n =
      (a / Real.sqrt (Real.log n)) * roundRatio a n := by
  have hs := Real.sqrt_pos.mpr hL
  have he := reciprocalCut_pos a (zero_lt_one.trans hn)
  have hdiv : Real.log n / Real.sqrt (Real.log n) = Real.sqrt (Real.log n) :=
    (div_eq_iff hs.ne').mpr (Real.mul_self_sqrt hL.le).symm
  apply (div_eq_iff he.ne').mpr
  calc
    _ = scale n * Real.sqrt (Real.log n) := (scale_mul_sqrt_log hL).symm
    _ = scale n * (Real.log n / Real.sqrt (Real.log n)) := by rw [hdiv]
    _ = a / Real.sqrt (Real.log n) * (scale n * Real.log n / a) := by
      field_simp [ha.ne', hs.ne']
    _ = _ := by rw [← endpoint_mul_roundRatio ha hn hL]; ring

private theorem eventually_root_lt_cut {A : ℕ → ℝ} (hA : Tendsto A atTop atTop)
    (hsmall : Tendsto (fun n => A n / Real.sqrt (Real.log n)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) < reciprocalCut (A n) n := by
  have hratio : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) / reciprocalCut (A n) n) atTop (𝓝 0) := by
    have h := hsmall.mul (tendsto_roundRatio hA)
    simp only [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hA.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℕ)] with n ha hn
    have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    exact (root_div_endpoint ha hn hL).symm
  filter_upwards [hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop (0 : ℕ)] with n h hn
  exact (div_lt_one (reciprocalCut_pos (A n) hn)).mp h

private theorem tendsto_log_cut_div_log {A : ℕ → ℝ} (hA : Tendsto A atTop atTop)
    (hroot : ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) < reciprocalCut (A n) n) :
    Tendsto (fun n => Real.log (reciprocalCut (A n) n) / Real.log n) atTop (𝓝 (1 / 2)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hU : Tendsto (fun n : ℕ => 1 / 2 + (Real.log (Real.log n) / Real.log n) / 2)
      atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add ((hll.comp hlog).div_const 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => 1 / 2) tendsto_const_nhds hU
  · filter_upwards [hroot, eventually_gt_atTop (1 : ℕ)] with n hr hn
    have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hLr := Real.log_le_log (Real.sqrt_pos.mpr (by positivity : 0 < (n : ℝ))) hr.le
    rw [Real.log_sqrt (by positivity)] at hLr
    exact (le_div_iff₀ hL).mpr (by linarith)
  · filter_upwards [hA.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℕ)] with n ha hn
    have hapos : 0 < A n := zero_lt_one.trans_le ha
    have hcast : (1 : ℝ) < n := by exact_mod_cast hn
    have hL := Real.log_pos hcast
    have hy := scale_pos_of_one_lt hn
    have he := reciprocalCut_pos (A n) (zero_lt_one.trans hn)
    have hu : reciprocalCut (A n) n ≤ scale n * Real.log n := by
      calc
        _ = reciprocalCut (A n) n * 1 := by ring
        _ ≤ reciprocalCut (A n) n * roundRatio (A n) n :=
          mul_le_mul_of_nonneg_left (roundRatio_ge_one (mul_pos hapos hy)) he.le
        _ = scale n * Real.log n / A n := endpoint_mul_roundRatio hapos hn hL
        _ ≤ _ := div_le_self (mul_pos hy hL).le ha
    have hlogy : Real.log (scale n) = (Real.log n - Real.log (Real.log n)) / 2 := by
      rw [scale, Real.log_sqrt (by positivity), Real.log_div (by positivity) hL.ne']
    calc
      _ ≤ Real.log (scale n * Real.log n) / Real.log n :=
        div_le_div_of_nonneg_right (Real.log_le_log he hu) hL.le
      _ = _ := by
        rw [Real.log_mul hy.ne' hL.ne', hlogy]
        field_simp [hL.ne']
        ring

private theorem tendsto_primeCounting_cut {A : ℕ → ℝ} (hA : Tendsto A atTop atTop)
    (hroot : ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) < reciprocalCut (A n) n) :
    Tendsto (fun n => A n * (Nat.primeCounting ⌊reciprocalCut (A n) n⌋₊ : ℝ) / scale n)
      atTop (𝓝 2) := by
  have hE : Tendsto (fun n => reciprocalCut (A n) n) atTop atTop :=
    tendsto_atTop_mono' _ (hroot.mono fun _ h => h.le)
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hfactor := (tendsto_roundRatio hA).mul (tendsto_log_cut_div_log hA hroot)
  have h := (OMAPNT.tendsto_primeCounting_div.comp hE).div hfactor (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [hA.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℕ),
    hE.eventually_gt_atTop 1] with n ha hn hEgt
  let E := reciprocalCut (A n) n
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hle : 0 < Real.log E := Real.log_pos hEgt
  have hy := scale_pos_of_one_lt hn
  change (((Nat.primeCounting ⌊E⌋₊ : ℝ) / (E / Real.log E)) /
      (roundRatio (A n) n * (Real.log E / Real.log n))) =
    A n * (Nat.primeCounting ⌊E⌋₊ : ℝ) / scale n
  have hden : (E / Real.log E) * (roundRatio (A n) n * (Real.log E / Real.log n)) =
      scale n / A n := by
    calc
      _ = (E * roundRatio (A n) n) / Real.log n := by field_simp [hle.ne']
      _ = _ := by
        rw [endpoint_mul_roundRatio ha hn hL]
        field_simp [hL.ne']
  rw [div_div, hden]
  field_simp [hy.ne', ha.ne']

private theorem root_prime_scale {n : ℕ} (hL : 0 < Real.log n) :
    Real.sqrt (n : ℝ) / Real.log (Real.sqrt (n : ℝ)) =
      2 * scale n / Real.sqrt (Real.log n) := by
  have hs := Real.sqrt_pos.mpr hL
  rw [Real.log_sqrt (by positivity), ← scale_mul_sqrt_log hL]
  apply (div_eq_div_iff (by positivity) hs.ne').mpr
  calc
    _ = scale n * (Real.sqrt (Real.log n) * Real.sqrt (Real.log n)) := by ring
    _ = scale n * Real.log n := by rw [Real.mul_self_sqrt hL.le]
    _ = _ := by ring

private theorem tendsto_primeCounting_root {A : ℕ → ℝ}
    (hsmall : Tendsto (fun n => A n / Real.sqrt (Real.log n)) atTop (𝓝 0)) :
    Tendsto (fun n => A n * (Nat.primeCounting n.sqrt : ℝ) / scale n) atTop (𝓝 0) := by
  have hT : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := (OMAPNT.tendsto_primeCounting_div.comp hT).mul (hsmall.const_mul 2)
  simp only [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hy := scale_pos_of_one_lt hn
  have hs := Real.sqrt_pos.mpr hL
  change ((Nat.primeCounting ⌊Real.sqrt (n : ℝ)⌋₊ : ℝ) /
    (Real.sqrt (n : ℝ) / Real.log (Real.sqrt (n : ℝ)))) *
      (2 * (A n / Real.sqrt (Real.log n))) = _
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt, root_prime_scale hL]
  field_simp [hy.ne', hs.ne']

theorem tendsto_tail_primes {A : ℕ → ℝ} (hA : Tendsto A atTop atTop)
    (hsmall : Tendsto (fun n => A n / Real.sqrt (Real.log n)) atTop (𝓝 0)) :
    Tendsto (fun n => A n * ((tailPrimes (A n) n).card : ℝ) / scale n) atTop (𝓝 2) := by
  have hr := eventually_root_lt_cut hA hsmall
  have h := (tendsto_primeCounting_cut hA hr).sub (tendsto_primeCounting_root hsmall)
  simp only [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hA.eventually_ge_atTop 0, hr] with n ha hroot
  have hN : n.sqrt ≤ ⌊reciprocalCut (A n) n⌋₊ :=
    Nat.le_floor (Real.nat_sqrt_le_real_sqrt.trans hroot.le)
  have hπ := Nat.monotone_primeCounting hN
  rw [tailPrimes_eq n ha, Finset.card_sdiff_of_subset (Nat.primesLE_mono hN),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting, Nat.cast_sub hπ]
  ring

/-- The occupied quotients above a growing cutoff have the PNT leading term. -/
theorem tendsto_tail_occupied {A : ℕ → ℝ} (hA : Tendsto A atTop atTop)
    (hsmall : Tendsto (fun n => A n / Real.sqrt (Real.log n)) atTop (𝓝 0)) :
    Tendsto (fun n => A n * ((tailOccupied (A n) n).card : ℝ) / scale n) atTop (𝓝 2) := by
  obtain ⟨C, _, hB⟩ := uniform_tail_occupancy_deficit
  have hdiff : Tendsto (fun n => A n * ((tailOccupied (A n) n).card : ℝ) / scale n -
    A n * ((tailPrimes (A n) n).card : ℝ) / scale n) atTop (𝓝 0) := by
    have hA2 : Tendsto (fun n => (A n) ^ 2) atTop atTop := by
      simpa only [pow_two] using hA.atTop_mul_atTop₀ hA
    have hrem : Tendsto (fun n => C / (A n) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hA2
    refine squeeze_zero_norm' ?_ hrem
    filter_upwards [hB 1 one_pos, hA.eventually_ge_atTop 1] with n hb ha
    have hapos : 0 < A n := zero_lt_one.trans_le ha
    rw [Real.norm_eq_abs, show A n * ((tailOccupied (A n) n).card : ℝ) / scale n -
      A n * ((tailPrimes (A n) n).card : ℝ) / scale n =
      A n * (((tailOccupied (A n) n).card : ℝ) / scale n -
        ((tailPrimes (A n) n).card : ℝ) / scale n) by ring, abs_mul, abs_of_pos hapos]
    calc
      _ ≤ A n * (C / A n ^ 3) := mul_le_mul_of_nonneg_left (hb (A n) ha) hapos.le
      _ = _ := by field_simp [hapos.ne']
  have h := hdiff.add (tendsto_tail_primes hA hsmall)
  simpa only [zero_add, sub_add_cancel] using h

end Erdos912PrimeCollisionTail
