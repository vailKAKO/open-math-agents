import OMAReductions.R_Erdos912_erdos_912_R2_H2_R1

/-!
# Binomial moments for the Erdos 912 quotient windows

The occupied-bin count is approximated by a fixed alternating sum of binomial moments,
with error bounded by the next moment. We specialize the resulting convergence criterion
to both windows in the merged reduction by @AlfredMelson (#33918), which uses the
large-prime quotients from @cj-55m (#27957).

For the underlying quotient-bin and moment route, see Will Sawin's MathOverflow answer
https://mathoverflow.net/a/413344. The prime moment hypotheses are explicit assumptions.
-/

open Filter Finset
open scoped Topology

namespace Erdos912WindowMoments

theorem binomial_remainder (d K : ℕ) :
    |(if 0 < d then (1 : ℝ) else 0) -
        ∑ k ∈ range K, (-1 : ℝ) ^ k * (d.choose (k + 1) : ℝ)| ≤ (d.choose (K + 1) : ℝ) := by
  cases d with
  | zero => simp
  | succ d =>
    have h : (∑ k ∈ range (K + 1), (-1 : ℝ) ^ k * ((d + 1).choose k : ℝ)) =
        (-1 : ℝ) ^ K * (d.choose K : ℝ) := by
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := d) (m := K))
    rw [Finset.sum_range_succ'] at h
    simp only [pow_succ, mul_neg, mul_one, neg_mul, sum_neg_distrib, pow_zero, Nat.choose_zero_right,
      Nat.cast_one] at h
    have hs : 1 - (∑ k ∈ range K, (-1 : ℝ) ^ k * ((d + 1).choose (k + 1) : ℝ)) =
        (-1 : ℝ) ^ K * (d.choose K : ℝ) := by linarith
    rw [if_pos (Nat.succ_pos d), hs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (show d.choose K ≤ (d + 1).choose (K + 1) by
      rw [Nat.choose_succ_succ']
      exact Nat.le_add_right _ _)

noncomputable def binomialMoment {ι : Type*} (I : Finset ι) (count : ι → ℕ) (k : ℕ) : ℝ :=
  ∑ j ∈ I, (Nat.choose (count j) (k + 1) : ℝ)

theorem occupied_remainder {ι : Type*} (I : Finset ι) (count : ι → ℕ) (K : ℕ) :
    |(((I.filter fun j => 0 < count j).card : ℕ) : ℝ) -
        ∑ k ∈ range K, (-1 : ℝ) ^ k * binomialMoment I count k| ≤ binomialMoment I count K := by
  have hcard : (((I.filter fun j => 0 < count j).card : ℕ) : ℝ) =
      ∑ j ∈ I, if 0 < count j then (1 : ℝ) else 0 := by
    simp
  rw [hcard]
  simp_rw [binomialMoment, mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => binomial_remainder (count j) K)

theorem scaled_occupied_remainder {ι : Type*} (I : Finset ι) (count : ι → ℕ) (K : ℕ)
    {y : ℝ} (hy : 0 < y) :
    |((I.filter fun j => 0 < count j).card : ℝ) / y -
        ∑ k ∈ range K, (-1 : ℝ) ^ k * (binomialMoment I count k / y)| ≤
      binomialMoment I count K / y := by
  simp_rw [← mul_div_assoc, ← sum_div, ← sub_div, abs_div, abs_of_pos hy]
  exact div_le_div_of_nonneg_right (occupied_remainder I count K) hy.le

/-- Fixed-order limits and vanishing limiting error give a limit for the occupied count. -/
theorem tendsto_occupied_of_moments {ι : Type*} (I : ℕ → Finset ι) (count : ℕ → ι → ℕ)
    (scale μ : ℕ → ℝ) (hscale : ∀ᶠ n in atTop, 0 < scale n)
    (hμ : ∀ k, Tendsto (fun n => binomialMoment (I n) (count n) k / scale n) atTop (𝓝 (μ k)))
    (hμ0 : Tendsto μ atTop (𝓝 0)) :
    ∃ c, Tendsto (fun n => ((I n).filter fun j => 0 < count n j).card / scale n) atTop (𝓝 c) ∧
      ∀ K : ℕ, |c - ∑ k ∈ range K, (-1 : ℝ) ^ k * μ k| ≤ μ K := by
  let occ (n : ℕ) : ℝ := ((I n).filter fun j => 0 < count n j).card / scale n
  let moment (k n : ℕ) := binomialMoment (I n) (count n) k / scale n
  let truncated (K n : ℕ) : ℝ := ∑ k ∈ range K, (-1 : ℝ) ^ k * moment k n
  let limitPrefix (K : ℕ) : ℝ := ∑ k ∈ range K, (-1 : ℝ) ^ k * μ k
  have htruncated (K : ℕ) : Tendsto (truncated K) atTop (𝓝 (limitPrefix K)) :=
    tendsto_finsetSum _ fun k _ => (hμ k).const_mul _
  have habs (K : ℕ) : ∀ᶠ n in atTop, |occ n - truncated K n| ≤ moment K n := by
    filter_upwards [hscale] with n hn
    exact scaled_occupied_remainder (I n) (count n) K hn
  have hC : CauchySeq occ := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨K, hK⟩ := (hμ0.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).exists
    have ht : ∀ᶠ n in atTop, moment K n < ε / 3 :=
      (hμ K).eventually (gt_mem_nhds (hK.trans (by linarith)))
    have happ : ∀ᶠ n in atTop, dist (occ n) (truncated K n) < ε / 3 := by
      filter_upwards [habs K, ht] with n ha hb
      exact (Real.dist_eq _ _).symm ▸ ha.trans_lt hb
    obtain ⟨N, hN⟩ := happ.exists_forall_of_atTop
    obtain ⟨P, hP⟩ := Metric.cauchySeq_iff.mp (htruncated K).cauchySeq (ε / 3) (by positivity)
    refine ⟨max N P, fun n hn m hm => ?_⟩
    have hn' := hN n ((le_max_left N P).trans hn)
    have hm' := hN m ((le_max_left N P).trans hm)
    have hp := hP n ((le_max_right N P).trans hn) m ((le_max_right N P).trans hm)
    have htri := dist_triangle4 (occ n) (truncated K n) (truncated K m) (occ m)
    rw [dist_comm (truncated K m) (occ m)] at htri
    linarith
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨c, hc, fun K => ?_⟩
  exact le_of_tendsto_of_tendsto (hc.sub (htruncated K)).abs (hμ K) (habs K)

private def largePrimes (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun p => p.Prime ∧ n < p * p

def primeFibre (n j : ℕ) : Finset ℕ :=
  (largePrimes n).filter fun p => n / p = j

def primeMultiplicity (n j : ℕ) : ℕ := (primeFibre n j).card

private theorem quotient_eq_iff {n p j : ℕ} (hp : 0 < p) (hj : 0 < j) :
    n / p = j ↔ n / (j + 1) < p ∧ p ≤ n / j := by
  have hupper : j ≤ n / p ↔ p ≤ n / j := by
    rw [Nat.le_div_iff_mul_le hp, Nat.le_div_iff_mul_le hj, mul_comm]
  have hlower : n / p < j + 1 ↔ n / (j + 1) < p := by
    rw [Nat.div_lt_iff_lt_mul hp, Nat.div_lt_iff_lt_mul (Nat.succ_pos j), mul_comm]
  constructor
  · intro h
    exact ⟨hlower.mp (h ▸ Nat.lt_succ_self j), hupper.mp h.ge⟩
  · rintro ⟨hl, hu⟩
    have hl' := hlower.mpr hl
    have hu' := hupper.mpr hu
    omega

/-- The strict square cutoff and the half-open reciprocal interval hold simultaneously. -/
theorem primeFibre_eq (n : ℕ) {j : ℕ} (hj : 0 < j) :
    primeFibre n j = (Nat.primesLE (n / j)) \ (Nat.primesLE (max n.sqrt (n / (j + 1)))) := by
  classical
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff]
  simp only [primeFibre, largePrimes, mem_filter, mem_range, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨_, hp, hsq⟩, hdiv⟩
    obtain ⟨hl, hu⟩ := (quotient_eq_iff hp.pos hj).mp hdiv
    have hs := Nat.sqrt_lt.mpr hsq
    exact ⟨⟨hu, hp⟩, fun h => (not_le.mpr (max_lt hs hl)) h.1⟩
  · rintro ⟨⟨hu, hp⟩, hnot⟩
    have hlt : max n.sqrt (n / (j + 1)) < p := lt_of_not_ge fun h => hnot ⟨h, hp⟩
    have hs := (le_max_left n.sqrt (n / (j + 1))).trans_lt hlt
    have hl := (le_max_right n.sqrt (n / (j + 1))).trans_lt hlt
    exact ⟨⟨Nat.lt_succ_of_le (hu.trans (Nat.div_le_self _ _)), hp, Nat.sqrt_lt.mp hs⟩,
      (quotient_eq_iff hp.pos hj).mpr ⟨hl, hu⟩⟩

theorem primeMultiplicity_eq (n : ℕ) {j : ℕ} (hj : 0 < j) :
    primeMultiplicity n j = Nat.primeCounting (n / j) -
      Nat.primeCounting (max n.sqrt (n / (j + 1))) := by
  rw [primeMultiplicity, primeFibre_eq n hj]
  let hi := n / j
  let lo := max n.sqrt (n / (j + 1))
  change ((Nat.primesLE hi) \ (Nat.primesLE lo)).card = Nat.primeCounting hi - Nat.primeCounting lo
  by_cases hlo : lo ≤ hi
  · rw [Finset.card_sdiff_of_subset (Nat.primesLE_mono hlo), Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  · have hhi : hi ≤ lo := le_of_not_ge hlo
    rw [Finset.sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono hhi), card_empty,
      Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting hhi)]

private def bins (n : ℕ) : Finset ℕ := (largePrimes n).image fun p => n / p

noncomputable def scale (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) / Real.log n)

def inWindow (upper : Bool) (M n j : ℕ) : Prop :=
  if upper then scale n < (j : ℝ) ∧ (j : ℝ) ≤ M * scale n
  else scale n / M < (j : ℝ) ∧ (j : ℝ) ≤ scale n

noncomputable def window (upper : Bool) (M n : ℕ) : Finset ℕ := by
  classical
  exact (range (n + 1)).filter (inWindow upper M n)

private theorem occupied_window_eq (upper : Bool) (M n : ℕ) :
    (by classical exact (bins n).filter (inWindow upper M n) : Finset ℕ) =
      (window upper M n).filter (fun j => 0 < primeMultiplicity n j) := by
  classical
  ext j
  simp only [bins, window, mem_filter, mem_range, mem_image, primeMultiplicity, primeFibre, card_pos]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hw⟩
    exact ⟨⟨Nat.lt_succ_of_le (Nat.div_le_self _ _), hw⟩, ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩⟩
  · rintro ⟨⟨_, hw⟩, p, hp⟩
    exact ⟨⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩, hw⟩

noncomputable def windowMoment (upper : Bool) (M k n : ℕ) : ℝ :=
  binomialMoment (window upper M n) (primeMultiplicity n) k / scale n

/-- The additional analytic premise, one family of fixed-order limits for each fixed window. -/
def WindowMomentLimits (upper : Bool) : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ μ : ℕ → ℝ,
    (∀ k, Tendsto (windowMoment upper M k) atTop (𝓝 (μ k))) ∧ Tendsto μ atTop (𝓝 0)

private theorem eventually_scale_pos : ∀ᶠ n : ℕ in atTop, 0 < scale n := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (Real.log_pos hn'))

theorem window_of_moments (upper : Bool) (M : ℕ) (μ : ℕ → ℝ)
    (hμ : ∀ k, Tendsto (windowMoment upper M k) atTop (𝓝 (μ k)))
    (hμ0 : Tendsto μ atTop (𝓝 0)) :
    ∃ c, Tendsto (fun n =>
      ((by classical exact (bins n).filter (inWindow upper M n) : Finset ℕ).card : ℝ) / scale n)
        atTop (𝓝 c) ∧ ∀ K, |c - ∑ k ∈ range K, (-1 : ℝ) ^ k * μ k| ≤ μ K := by
  simp_rw [occupied_window_eq]
  exact tendsto_occupied_of_moments (window upper M) primeMultiplicity scale μ eventually_scale_pos hμ hμ0

theorem lower_of_moments (h : WindowMomentLimits false) : OMA.R_Erdos912_erdos_912_R2_H2_R1.H1 := by
  intro M hM
  obtain ⟨μ, hμ, hμ0⟩ := h M hM
  obtain ⟨c, hc, _⟩ := window_of_moments false M μ hμ hμ0
  refine ⟨c, hc.congr (fun n => ?_)⟩
  unfold scale
  congr 2
  apply congrArg Finset.card
  apply Finset.ext
  intro j
  simp [bins, largePrimes, inWindow, scale]

theorem upper_of_moments (h : WindowMomentLimits true) : OMA.R_Erdos912_erdos_912_R2_H2_R1.H2 := by
  intro M hM
  obtain ⟨μ, hμ, hμ0⟩ := h M hM
  obtain ⟨c, hc, _⟩ := window_of_moments true M μ hμ hμ0
  refine ⟨c, hc.congr (fun n => ?_)⟩
  unfold scale
  congr 2
  apply congrArg Finset.card
  apply Finset.ext
  intro j
  simp [bins, largePrimes, inWindow, scale]

theorem parent_of_moments (hlower : WindowMomentLimits false) (hupper : WindowMomentLimits true) :
    OMA.R_Erdos912_erdos_912_R2.H2 :=
  OMA.R_Erdos912_erdos_912_R2_H2_R1.main (lower_of_moments hlower) (upper_of_moments hupper)

theorem fibre_boundary_controls :
    7 ∈ primeFibre 14 2 ∧ 7 ∉ primeFibre 21 2 ∧ 7 ∉ primeFibre 49 7 ∧ 11 ∈ primeFibre 49 4 := by
  decide

/-- Two matching moments can give different occupied counts in a finite collection of bins. -/
theorem first_two_moments_control :
    ∃ a b : ℕ → ℕ,
      (∀ k < 2, binomialMoment (range 4) a k = binomialMoment (range 4) b k) ∧
      ((range 4).filter fun j => 0 < a j).card ≠ ((range 4).filter fun j => 0 < b j).card := by
  let a (j : ℕ) : ℕ := if j = 0 then 0 else 2
  let b (j : ℕ) : ℕ := if j = 0 then 3 else 1
  refine ⟨a, b, ?_, by decide⟩
  intro k hk
  have he : (∑ j ∈ range 4, (a j).choose (k + 1)) = ∑ j ∈ range 4, (b j).choose (k + 1) := by
    interval_cases k <;> decide
  simpa only [binomialMoment, Nat.cast_sum] using congrArg (fun t : ℕ => (t : ℝ)) he

end Erdos912WindowMoments
