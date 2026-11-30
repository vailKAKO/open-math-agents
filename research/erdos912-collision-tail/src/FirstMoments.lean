import FrozenWindowMoments
import PrimeNumberTheoremDonor

/-!
# First prime moments in the Erdős 912 reciprocal windows

The proof counts each prime witness in one reciprocal interval, including collisions between
witnesses with the same quotient. The asymptotic uses the PNT kit from merged PR #5619 by
@Genbox. The endpoint estimates are from the independently checked PrimeEndpoints.lean
auxiliary. The two limits use the actual frozen windowMoment definitions.

See Erdős, *Miscellaneous problems in number theory*, Congr. Numer. 34 (1982), pp. 25–26,
and Will Sawin's argument at https://mathoverflow.net/a/413344 for the mathematical context.
-/

open Filter Finset Erdos912WindowMoments
open scoped Topology

namespace E912Endpoint

noncomputable def y (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) / Real.log n)

noncomputable def endpoint (γ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / ((⌊γ * y n⌋₊ : ℝ) + 1)

private noncomputable def normalizedDenom (γ : ℝ) (n : ℕ) : ℝ :=
  ((⌊γ * y n⌋₊ : ℝ) + 1) / y n

private theorem tendsto_cast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

private theorem tendsto_log_nat : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_cast

private theorem tendsto_log_div_self :
    Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

theorem tendsto_y_atTop : Tendsto y atTop atTop := by
  have hsmall : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_log_div_self.comp tendsto_cast, ?_⟩
    filter_upwards [tendsto_log_nat.eventually_gt_atTop 0, tendsto_cast.eventually_gt_atTop 0]
      with n hlog hn using div_pos hlog hn
  apply Real.tendsto_sqrt_atTop.comp
  have hinv := hsmall.inv_tendsto_nhdsGT_zero
  change Tendsto (fun n : ℕ => (Real.log n / n)⁻¹) atTop atTop at hinv
  simpa only [inv_div] using hinv

private theorem tendsto_normalizedDenom {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (normalizedDenom γ) atTop (𝓝 γ) := by
  have hupper : Tendsto (fun n : ℕ => γ + 1 / y n) atTop (𝓝 γ) := by
    simpa using (tendsto_const_nhds (x := γ)).add (tendsto_y_atTop.const_div_atTop 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => γ) tendsto_const_nhds hupper
  · filter_upwards [tendsto_y_atTop.eventually_gt_atTop 0] with n hy
    exact (le_div_iff₀ hy).mpr (Nat.lt_floor_add_one (γ * y n)).le
  · filter_upwards [tendsto_y_atTop.eventually_gt_atTop 0] with n hy
    rw [normalizedDenom, div_le_iff₀ hy, add_mul, div_mul_cancel₀ _ hy.ne']
    exact add_le_add_left (Nat.floor_le (mul_nonneg hγ.le hy.le)) 1

private theorem endpoint_mul_normalizedDenom (γ : ℝ) (n : ℕ)
    (hn : 0 < (n : ℝ)) (hlog : 0 < Real.log n) :
    endpoint γ n * normalizedDenom γ n = y n * Real.log n := by
  have hy : 0 < y n := Real.sqrt_pos.2 (div_pos hn hlog)
  have hsquare : y n ^ 2 = (n : ℝ) / Real.log n :=
    Real.sq_sqrt (div_nonneg hn.le hlog.le)
  have hden : 0 < (⌊γ * y n⌋₊ : ℝ) + 1 := by positivity
  calc
    endpoint γ n * normalizedDenom γ n = (n : ℝ) / y n := by
      unfold endpoint normalizedDenom
      field_simp
    _ = y n * Real.log n := by
      apply (div_eq_iff hy.ne').mpr
      calc
        (n : ℝ) = y n ^ 2 * Real.log n := ((eq_div_iff hlog.ne').mp hsquare).symm
        _ = y n * Real.log n * y n := by ring

theorem eventually_sqrt_lt_endpoint {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) < endpoint γ n := by
  have hD := tendsto_normalizedDenom hγ
  have hsqrtLog : Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_log_nat
  filter_upwards [hD.eventually (gt_mem_nhds (show γ < γ + 1 by linarith)),
    hsqrtLog.eventually_gt_atTop (γ + 1), tendsto_cast.eventually_gt_atTop 0,
    tendsto_log_nat.eventually_gt_atTop 0, hD.eventually (lt_mem_nhds hγ)]
    with n hdu hsu hn hlog hd
  have hy : 0 < y n := Real.sqrt_pos.2 (div_pos hn hlog)
  have hl : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.2 hlog
  apply (mul_lt_mul_iff_left₀ hd).mp
  rw [endpoint_mul_normalizedDenom γ n hn hlog]
  calc
    Real.sqrt (n : ℝ) * normalizedDenom γ n =
        (y n * Real.sqrt (Real.log n)) * normalizedDenom γ n := by
          rw [y, Real.sqrt_div hn.le, div_mul_cancel₀ _ hl.ne']
    _ < (y n * Real.sqrt (Real.log n)) * Real.sqrt (Real.log n) :=
      mul_lt_mul_of_pos_left (hdu.trans hsu) (mul_pos hy hl)
    _ = y n * Real.log n := by rw [mul_assoc, Real.mul_self_sqrt hlog.le]

theorem tendsto_endpoint_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (endpoint γ) atTop atTop :=
  tendsto_atTop_mono' _ ((eventually_sqrt_lt_endpoint hγ).mono (fun _ hn => hn.le))
    (Real.tendsto_sqrt_atTop.comp tendsto_cast)

private theorem tendsto_log_endpoint_div_log {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => Real.log (endpoint γ n) / Real.log n) atTop (𝓝 (1 / 2)) := by
  have hD := tendsto_normalizedDenom hγ
  have hlogD : Tendsto (fun n : ℕ => Real.log (normalizedDenom γ n)) atTop (𝓝 (Real.log γ)) :=
    (Real.continuousAt_log hγ.ne').tendsto.comp hD
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
    tendsto_log_div_self.comp tendsto_log_nat
  have h : Tendsto (fun n : ℕ => 1 / 2 + (Real.log (Real.log n) / Real.log n) / 2
      - Real.log (normalizedDenom γ n) / Real.log n) atTop (𝓝 (1 / 2)) := by
    simpa using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add (hll.div_const 2)).sub
      (hlogD.div_atTop tendsto_log_nat)
  refine h.congr' ?_
  filter_upwards [tendsto_cast.eventually_gt_atTop 0, tendsto_log_nat.eventually_gt_atTop 0,
    hD.eventually (lt_mem_nhds hγ)] with n hn hlog hd
  have hy : 0 < y n := Real.sqrt_pos.2 (div_pos hn hlog)
  have hend : endpoint γ n = y n * Real.log n / normalizedDenom γ n :=
    (eq_div_iff hd.ne').mpr (endpoint_mul_normalizedDenom γ n hn hlog)
  have hlogy : Real.log (y n) = (Real.log n - Real.log (Real.log n)) / 2 := by
    rw [y, Real.log_sqrt (div_nonneg hn.le hlog.le), Real.log_div hn.ne' hlog.ne']
  change _ = Real.log (endpoint γ n) / Real.log n
  rw [hend, Real.log_div (mul_pos hy hlog).ne' hd.ne', Real.log_mul hy.ne' hlog.ne', hlogy]
  field_simp [hlog.ne']
  ring

theorem tendsto_primeCounting_endpoint_div_y
    (hPNT : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x))
      atTop (𝓝 1)) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => (Nat.primeCounting ⌊endpoint γ n⌋₊ : ℝ) / y n)
      atTop (𝓝 (2 / γ)) := by
  have hfactor := (tendsto_normalizedDenom hγ).mul (tendsto_log_endpoint_div_log hγ)
  have h := (hPNT.comp (tendsto_endpoint_atTop hγ)).div hfactor
    (mul_ne_zero hγ.ne' (by norm_num))
  have hvalue : (1 : ℝ) / (γ * (1 / 2)) = 2 / γ := by ring
  rw [← hvalue]
  refine h.congr' ?_
  filter_upwards [tendsto_cast.eventually_gt_atTop 0, tendsto_log_nat.eventually_gt_atTop 0,
    (tendsto_endpoint_atTop hγ).eventually_gt_atTop 1] with n hn hlog he
  have hlogE := Real.log_pos he
  change ((Nat.primeCounting ⌊endpoint γ n⌋₊ : ℝ) / (endpoint γ n / Real.log (endpoint γ n))) /
    (normalizedDenom γ n * (Real.log (endpoint γ n) / Real.log n)) = _
  have hf : (endpoint γ n / Real.log (endpoint γ n)) *
      (normalizedDenom γ n * (Real.log (endpoint γ n) / Real.log n)) =
      (endpoint γ n * normalizedDenom γ n) / Real.log n := by
    field_simp [hlog.ne', hlogE.ne']
  rw [div_div, hf, endpoint_mul_normalizedDenom γ n hn hlog, mul_div_cancel_right₀ _ hlog.ne']


end E912Endpoint

namespace Erdos912PrimeFirstMoment

private def largePrimes (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun p => p.Prime ∧ n < p * p

private theorem first_moment_eq_card_filter (n : ℕ) (I : Finset ℕ) :
    binomialMoment I (primeMultiplicity n) 0 =
      (((largePrimes n).filter fun p => n / p ∈ I).card : ℝ) := by
  classical
  let P := (largePrimes n).filter fun p => n / p ∈ I
  have hmaps : ∀ p ∈ P, n / p ∈ I := fun p hp => (mem_filter.mp hp).2
  have hfibre (j : ℕ) (hj : j ∈ I) : P.filter (fun p => n / p = j) = primeFibre n j := by
    change P.filter (fun p => n / p = j) = (largePrimes n).filter (fun p => n / p = j)
    ext p
    simp only [P, mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, he⟩
      exact ⟨hp, he⟩
    · rintro ⟨hp, he⟩
      exact ⟨⟨hp, he.symm ▸ hj⟩, he⟩
  calc
    _ = ∑ j ∈ I, ∑ p ∈ P.filter (fun p => n / p = j), (1 : ℝ) := by
      simp only [binomialMoment, zero_add, Nat.choose_one_right]
      apply sum_congr rfl
      intro j hj
      rw [hfibre j hj]
      simp [primeMultiplicity]
    _ = ∑ p ∈ P, (1 : ℝ) := sum_fiberwise_of_maps_to hmaps _
    _ = _ := by simp [P]

noncomputable def reciprocalCut (a : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / ((Nat.floor (a * scale n) : ℝ) + 1)

noncomputable def windowBetween (a b : ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact (range (n + 1)).filter fun j => a * scale n < (j : ℝ) ∧ (j : ℝ) ≤ b * scale n

private theorem scale_nonneg (n : ℕ) : 0 ≤ scale n :=
  Real.sqrt_nonneg _

private theorem quotient_le_iff {n p : ℕ} (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c) :
    ((n / p : ℕ) : ℝ) ≤ c ↔ (n : ℝ) / ((Nat.floor c : ℝ) + 1) < (p : ℝ) := by
  rw [← Nat.le_floor_iff hc, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp,
    div_lt_iff₀ (by positivity : 0 < (Nat.floor c : ℝ) + 1)]
  exact_mod_cast (show n < (Nat.floor c + 1) * p ↔ n < p * (Nat.floor c + 1) by rw [mul_comm])

private theorem quotient_mem_window {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ)
    {p : ℕ} (hp : 0 < p) :
    n / p ∈ windowBetween a b n ↔ (p : ℝ) ≤ reciprocalCut a n ∧ reciprocalCut b n < (p : ℝ) := by
  classical
  have hq : n / p < n + 1 := Nat.lt_succ_of_le (Nat.div_le_self _ _)
  have hleft := not_congr (quotient_le_iff (n := n) hp (mul_nonneg ha (scale_nonneg n)))
  have hright := quotient_le_iff (n := n) hp (mul_nonneg hb (scale_nonneg n))
  simp only [windowBetween, mem_filter, mem_range, hq, true_and]
  exact and_congr (by simpa only [not_le, not_lt, reciprocalCut] using hleft) hright

private theorem reciprocalCut_nonneg (a : ℝ) (n : ℕ) : 0 ≤ reciprocalCut a n := by
  unfold reciprocalCut
  positivity

private theorem reciprocalCut_le_nat (a : ℝ) (n : ℕ) : reciprocalCut a n ≤ (n : ℝ) := by
  unfold reciprocalCut
  exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) ⌊a * scale n⌋₊])

theorem reciprocalCut_antitone (n : ℕ) : Antitone fun a => reciprocalCut a n := by
  intro a b hab
  have h : Nat.floor (a * scale n) ≤ Nat.floor (b * scale n) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hab (scale_nonneg n))
  unfold reciprocalCut
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

/-- Adjacent quotient bins combine to a single interval with the native square cutoff. -/
theorem first_moment_raw_eq (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    binomialMoment (windowBetween a b n) (primeMultiplicity n) 0 =
      ((Nat.primeCounting ⌊reciprocalCut a n⌋₊ -
        Nat.primeCounting ⌊max (n.sqrt : ℝ) (reciprocalCut b n)⌋₊ : ℕ) : ℝ) := by
  classical
  let hi := reciprocalCut a n
  let lo := max (n.sqrt : ℝ) (reciprocalCut b n)
  have hhi0 : 0 ≤ hi := reciprocalCut_nonneg a n
  have hlo0 : 0 ≤ lo := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  have hset :
      (largePrimes n).filter (fun p => n / p ∈ windowBetween a b n) =
        Nat.primesLE ⌊hi⌋₊ \ Nat.primesLE ⌊lo⌋₊ := by
    apply Finset.ext
    intro p
    rw [Finset.mem_sdiff]
    simp only [largePrimes, mem_filter, mem_range, Nat.mem_primesLE, Nat.le_floor_iff hhi0, Nat.le_floor_iff hlo0]
    constructor
    · rintro ⟨⟨_, hp, hsq⟩, hquot⟩
      obtain ⟨hupper, hlower⟩ := (quotient_mem_window ha hb n hp.pos).mp hquot
      have hs : (n.sqrt : ℝ) < (p : ℝ) := by exact_mod_cast Nat.sqrt_lt.mpr hsq
      exact ⟨⟨hupper, hp⟩, fun h => (not_le.mpr (max_lt hs hlower)) h.1⟩
    · rintro ⟨⟨hupper, hp⟩, hnot⟩
      have hlo : lo < (p : ℝ) := lt_of_not_ge fun he => hnot ⟨he, hp⟩
      have hlow := (le_max_right (n.sqrt : ℝ) (reciprocalCut b n)).trans_lt hlo
      have hs : (n.sqrt : ℝ) < (p : ℝ) := (le_max_left _ _).trans_lt hlo
      have hbound : p ≤ n := by exact_mod_cast hupper.trans (reciprocalCut_le_nat a n)
      refine ⟨⟨Nat.lt_succ_of_le hbound, hp, Nat.sqrt_lt.mp ?_⟩, (quotient_mem_window ha hb n hp.pos).mpr ⟨hupper, hlow⟩⟩
      exact_mod_cast hs
  rw [first_moment_eq_card_filter, hset]
  change ((Nat.primesLE ⌊hi⌋₊ \ Nat.primesLE ⌊lo⌋₊).card : ℝ) =
      ((Nat.primeCounting ⌊hi⌋₊ - Nat.primeCounting ⌊lo⌋₊ : ℕ) : ℝ)
  by_cases h : ⌊lo⌋₊ ≤ ⌊hi⌋₊
  · rw [Finset.card_sdiff_of_subset (Nat.primesLE_mono h),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  · have h' : ⌊hi⌋₊ ≤ ⌊lo⌋₊ := le_of_not_ge h
    rw [Finset.sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono h'), card_empty,
      Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting h')]

theorem lower_window_eq (M n : ℕ) : windowBetween (1 / (M : ℝ)) 1 n = window false M n := by
  classical
  apply Finset.ext
  intro j
  simp [windowBetween, window, inWindow, div_eq_mul_inv, mul_comm]

theorem upper_window_eq (M n : ℕ) : windowBetween 1 M n = window true M n := by
  classical
  apply Finset.ext
  intro j
  simp [windowBetween, window, inWindow]

/-- The first moment on a fixed positive reciprocal window, with every prime witness counted. -/
theorem tendsto_first_moment_between {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun n => binomialMoment (windowBetween a b n) (primeMultiplicity n) 0 / scale n)
      atTop (𝓝 (2 / a - 2 / b)) := by
  have hb := ha.trans_le hab
  have hA : Tendsto (fun n => (Nat.primeCounting ⌊reciprocalCut a n⌋₊ : ℝ) / scale n)
      atTop (𝓝 (2 / a)) :=
    E912Endpoint.tendsto_primeCounting_endpoint_div_y OMAPNT.tendsto_primeCounting_div ha
  have hB : Tendsto (fun n => (Nat.primeCounting ⌊reciprocalCut b n⌋₊ : ℝ) / scale n)
      atTop (𝓝 (2 / b)) :=
    E912Endpoint.tendsto_primeCounting_endpoint_div_y OMAPNT.tendsto_primeCounting_div hb
  have hcut : ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) < reciprocalCut b n :=
    E912Endpoint.eventually_sqrt_lt_endpoint hb
  refine (hA.sub hB).congr' ?_
  filter_upwards [hcut] with n hn
  have hs : (n.sqrt : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  have hdiv := Nat.monotone_primeCounting (Nat.floor_mono (reciprocalCut_antitone n hab))
  change (Nat.primeCounting ⌊reciprocalCut a n⌋₊ : ℝ) / scale n -
      (Nat.primeCounting ⌊reciprocalCut b n⌋₊ : ℝ) / scale n =
    binomialMoment (windowBetween a b n) (primeMultiplicity n) 0 / scale n
  rw [first_moment_raw_eq n ha.le hb.le, max_eq_right (hs.trans hn.le), Nat.cast_sub hdiv, sub_div]

theorem tendsto_lower_first_moment (M : ℕ) (hM : 1 ≤ M) :
    Tendsto (windowMoment false M 0) atTop (𝓝 (2 * ((M : ℝ) - 1))) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : 0 < (M : ℝ) := by linarith
  have h := tendsto_first_moment_between (a := 1 / (M : ℝ)) (b := 1) (one_div_pos.mpr hp)
    ((div_le_one hp).mpr hM')
  have he : (2 : ℝ) / (1 / (M : ℝ)) - 2 / 1 = 2 * ((M : ℝ) - 1) := by
    field_simp
  rw [he] at h
  change Tendsto (fun n => binomialMoment (window false M n) (primeMultiplicity n) 0 / scale n)
    atTop (𝓝 (2 * ((M : ℝ) - 1)))
  simpa only [lower_window_eq] using h

theorem tendsto_upper_first_moment (M : ℕ) (hM : 1 ≤ M) :
    Tendsto (windowMoment true M 0) atTop (𝓝 (2 * (1 - 1 / (M : ℝ)))) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h := tendsto_first_moment_between (a := 1) (b := (M : ℝ)) zero_lt_one hM'
  have he : (2 : ℝ) / 1 - 2 / (M : ℝ) = 2 * (1 - 1 / (M : ℝ)) := by ring
  rw [he] at h
  change Tendsto (fun n => binomialMoment (window true M n) (primeMultiplicity n) 0 / scale n)
    atTop (𝓝 (2 * (1 - 1 / (M : ℝ))))
  simpa only [upper_window_eq] using h

theorem windowMoment_one (upper : Bool) (k n : ℕ) : windowMoment upper 1 k n = 0 := by
  classical
  have hempty : window upper 1 n = ∅ := by
    apply Finset.ext
    intro j
    simp only [window, mem_filter, Finset.notMem_empty, iff_false]
    intro hj
    have hw := hj.2
    cases upper <;> simp [inWindow] at hw <;> exact (not_lt_of_ge hw.2) hw.1
  simp [windowMoment, hempty, binomialMoment]

private theorem window_card_le (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((windowBetween a b n).card : ℝ) ≤ (b - a) * scale n + 1 := by
  have hl : 0 ≤ a * scale n := mul_nonneg ha (Real.sqrt_nonneg _)
  have hu : 0 ≤ b * scale n := mul_nonneg (ha.trans hab) (Real.sqrt_nonneg _)
  have hsub : windowBetween a b n ⊆ Ioc ⌊a * scale n⌋₊ ⌊b * scale n⌋₊ := by
    intro j hj
    obtain ⟨hlj, huj⟩ := (mem_filter.mp hj).2
    exact mem_Ioc.mpr ⟨lt_of_not_ge fun hj' => hlj.not_ge ((Nat.le_floor_iff hl).mp hj'),
      (Nat.le_floor_iff hu).mpr huj⟩
  have hcard := card_le_card hsub
  rw [Nat.card_Ioc] at hcard
  have hcast : ((windowBetween a b n).card : ℝ) ≤
      (⌊b * scale n⌋₊ - ⌊a * scale n⌋₊ : ℕ) := by exact_mod_cast hcard
  have hfloors : ⌊a * scale n⌋₊ ≤ ⌊b * scale n⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hab (scale_nonneg n))
  rw [Nat.cast_sub hfloors] at hcast
  rw [sub_mul]
  linarith [Nat.floor_le hu, Nat.lt_floor_add_one (a * scale n)]

private theorem choose_two_affine_lower (d : ℕ) (μ : ℝ) :
    (μ - 1 / 2) * (d : ℝ) - μ ^ 2 / 2 ≤ (d.choose 2 : ℝ) := by
  have hchoose : (d.choose 2 : ℝ) * 2 = (d : ℝ) * ((d : ℝ) - 1) := by
    by_cases hd : d = 0
    · simp [hd]
    · have h : (d.choose 2 : ℝ) * 2 = (d : ℝ) * ((d - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show d.choose 2 * 2 = d * (d - 1) by
          simpa only [Nat.choose_one_right] using Nat.choose_succ_right_eq d 1)
      rwa [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hd), Nat.cast_one] at h
  nlinarith [sq_nonneg ((d : ℝ) - μ)]

private theorem second_moment_lower (I : Finset ℕ) (d : ℕ → ℕ) (μ : ℝ) :
    (μ - 1 / 2) * binomialMoment I d 0 - (μ ^ 2 / 2) * (I.card : ℝ) ≤ binomialMoment I d 1 := by
  simp only [binomialMoment, zero_add, Nat.choose_one_right, Nat.reduceAdd]
  calc
    _ = ∑ j ∈ I, ((μ - 1 / 2) * (d j : ℝ) - μ ^ 2 / 2) := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm (I.card : ℝ)]
    _ ≤ _ := sum_le_sum fun j _ => choose_two_affine_lower (d j) μ

/-- In the lower native window the second moment has a positive lower bound when $M>1$. -/
theorem lower_second_moment_eventually (M : ℕ) (hM : 1 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (2 * (M : ℝ) - 1) * ((M : ℝ) - 1) - ε ≤ windowMoment false M 1 n := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : 0 < (M : ℝ) := by linarith
  have hY : Tendsto scale atTop atTop := E912Endpoint.tendsto_y_atTop
  let μ : ℝ := 2 * M
  let comparison (n : ℕ) : ℝ :=
    (μ - 1 / 2) * windowMoment false M 0 n - (μ ^ 2 / 2) * (1 - 1 / (M : ℝ) + 1 / scale n)
  let bound : ℝ := (2 * (M : ℝ) - 1) * ((M : ℝ) - 1)
  have hlimit : Tendsto comparison atTop (𝓝 bound) := by
    have h := ((tendsto_lower_first_moment M hM).const_mul (μ - 1 / 2)).sub
      (((tendsto_const_nhds (x := 1 - 1 / (M : ℝ))).add (hY.const_div_atTop 1)).const_mul (μ ^ 2 / 2))
    have hval : (μ - 1 / 2) * (2 * ((M : ℝ) - 1)) -
        (μ ^ 2 / 2) * (1 - 1 / (M : ℝ) + 0) = bound := by
      dsimp [μ, bound]
      field_simp
      ring
    rwa [hval] at h
  have hbound : ∀ᶠ n in atTop, bound - ε < comparison n :=
    hlimit.eventually (lt_mem_nhds (sub_lt_self _ hε))
  filter_upwards [hY.eventually_gt_atTop 0, hbound] with n hy hn
  have hcard := window_card_le n (div_nonneg zero_le_one hp.le) ((div_le_one hp).mpr hM')
  rw [lower_window_eq] at hcard
  have hcard' : ((window false M n).card : ℝ) / scale n ≤ (1 - 1 / (M : ℝ)) + 1 / scale n := by
    apply (div_le_iff₀ hy).mpr
    rwa [add_mul, div_mul_cancel₀ _ hy.ne']
  have hm := div_le_div_of_nonneg_right (second_moment_lower (window false M n) (primeMultiplicity n) μ) hy.le
  rw [sub_div, mul_div_assoc, mul_div_assoc] at hm
  calc
    _ ≤ comparison n := hn.le
    _ ≤ (μ - 1 / 2) * windowMoment false M 0 n -
        (μ ^ 2 / 2) * (((window false M n).card : ℝ) / scale n) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hcard' (by positivity)) _
    _ ≤ _ := hm

end Erdos912PrimeFirstMoment
