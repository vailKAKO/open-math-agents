import Block
import IntervalAsymptotic

/-! Prime divisors of a smooth block are counted over the actual multiplier windows. -/

open Finset

namespace Erdos961Gap

def divisorIndices (k u t : ℕ) : Finset ℕ := Ioc (u / k) ((u + t) / t)

private def quotientPrimes (u t j : ℕ) : Finset ℕ :=
  (Ioc (u / j) ((u + t) / j)).filter Nat.Prime

private theorem quotientPrimes_eq_real (u t j : ℕ) :
    quotientPrimes u t j =
      primesRealIoc ((u : ℝ) / j) ((u : ℝ) / j + (t : ℝ) / j) := by
  simp only [quotientPrimes, primesRealIoc, ← add_div, ← Nat.cast_add,
    Nat.floor_div_natCast, Nat.floor_natCast]

theorem choose_primeFactors_card_from_windows {k u t : ℕ} (hk : 0 < k) (ht : 0 < t)
    (hn : ¬ HasLargeFactor k u t) :
    #((u + t).choose t).primeFactors ≤ (Nat.primesLE t).card +
      ∑ j ∈ divisorIndices k u t, (primesRealIoc ((u : ℝ) / j)
        ((u : ℝ) / j + (t : ℝ) / j)).card := by
  have hcover : ((u + t).choose t).primeFactors ⊆
      Nat.primesLE t ∪ (divisorIndices k u t).biUnion (quotientPrimes u t) := by
    intro p hp
    obtain ⟨hpk, hpr⟩ := Nat.mem_primesLE.mp (primeFactors_subset_of_no_large_factor hn hp)
    by_cases hpt : p ≤ t
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨hpt, hpr⟩)
    · obtain ⟨n, hni, j, rfl⟩ := primeFactor_choose_hits_block hpr (Nat.dvd_of_mem_primeFactors hp)
      obtain ⟨hul, hur⟩ := mem_Ioc.mp hni
      have hul' : u < j * p := by rwa [mul_comm]
      have hur' : j * p ≤ u + t := by rwa [mul_comm]
      have hj : j ∈ divisorIndices k u t := mem_Ioc.mpr ⟨
        (Nat.div_lt_iff_lt_mul hk).2 (hul'.trans_le (Nat.mul_le_mul_left _ hpk)),
        (Nat.le_div_iff_mul_le ht).2 ((Nat.mul_le_mul_left _ (le_of_not_ge hpt)).trans hur')⟩
      have hj0 : 0 < j := zero_le'.trans_lt (mem_Ioc.mp hj).1
      have hmem : p ∈ quotientPrimes u t j := mem_filter.mpr ⟨mem_Ioc.mpr ⟨
        (Nat.div_lt_iff_lt_mul hj0).2 hul, (Nat.le_div_iff_mul_le hj0).2 hur⟩, hpr⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨j, hj, hmem⟩)
  calc
    _ ≤ #(Nat.primesLE t ∪ (divisorIndices k u t).biUnion (quotientPrimes u t)) := card_le_card hcover
    _ ≤ (Nat.primesLE t).card + #((divisorIndices k u t).biUnion (quotientPrimes u t)) :=
      card_union_le _ _
    _ ≤ _ := by
      simp_rw [← quotientPrimes_eq_real]
      exact Nat.add_le_add_left card_biUnion_le _

theorem sum_inv_divisorIndices_le {k u t : ℕ} (hku : k ≤ u) (ht : 0 < t) (htk : t ≤ k) :
    (∑ j ∈ divisorIndices k u t, (j : ℝ)⁻¹) ≤
      1 + Real.log (2 * (k : ℝ) / t) := by
  let a := u / k
  let b := (u + t) / t
  have hk : 0 < k := ht.trans_le htk
  have hu : 0 < u := hk.trans_le hku
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have huR : 0 < (u : ℝ) := by exact_mod_cast hu
  have htu : (t : ℝ) ≤ u := by exact_mod_cast htk.trans hku
  have ha : 1 ≤ a := Nat.div_pos hku hk
  have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hb : 0 < b := Nat.div_pos (by omega) ht
  have hfloor (n d : ℕ) : ⌊(n : ℝ) / d⌋₊ = n / d := by
    rw [Nat.floor_div_natCast, Nat.floor_natCast]
  have hlo : (u : ℝ) / k < (a : ℝ) + 1 := by
    dsimp [a]
    rw [← hfloor u k]
    exact Nat.lt_floor_add_one _
  have hhi : (b : ℝ) ≤ (2 * (u : ℝ)) / t := by
    calc
      _ ≤ (((u : ℝ) + t) / t) := by
        dsimp [b]
        rw [← hfloor (u + t) t, Nat.cast_add]
        exact Nat.floor_le (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [htu]) htR.le
  have hratio : (b : ℝ) / ((a : ℝ) + 1) ≤ 2 * (k : ℝ) / t := calc
    _ ≤ ((2 * (u : ℝ)) / t) / ((a : ℝ) + 1) := div_le_div_of_nonneg_right hhi ha1.le
    _ ≤ ((2 * (u : ℝ)) / t) / ((u : ℝ) / k) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlo.le
    _ = _ := by field_simp
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hlog := Real.log_le_log (div_pos hbR ha1) hratio
  rw [Real.log_div hbR.ne' ha1.ne'] at hlog
  change (∑ j ∈ Ioc a b, (j : ℝ)⁻¹) ≤ _
  by_cases hab : a ≤ b
  · have heq : Icc 1 b = Icc 1 a ∪ Ioc a b := by
      ext j
      simp only [mem_Icc, mem_Ioc, mem_union]
      omega
    have hdis : Disjoint (Icc 1 a) (Ioc a b) := by
      rw [disjoint_left]
      intro j hj hJ
      exact (not_lt_of_ge (mem_Icc.mp hj).2) (mem_Ioc.mp hJ).1
    have hh := sum_union (f := fun j : ℕ => (j : ℝ)⁻¹) hdis
    rw [← heq] at hh
    have h₁ := harmonic_le_one_add_log b
    have h₂ := log_add_one_le_harmonic a
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add,
      Nat.cast_one] at h₁ h₂
    linarith only [hh, h₁, h₂, hlog]
  · have hEmpty : Ioc a b = ∅ := by
      ext j
      simp only [mem_Ioc, notMem_empty, iff_false]
      omega
    rw [hEmpty, sum_empty]
    have hlog0 : 0 ≤ Real.log (2 * (k : ℝ) / t) := Real.log_nonneg
      ((one_le_div₀ htR).mpr (by linarith [show (t : ℝ) ≤ k by exact_mod_cast htk]))
    linarith

/-- Transfer a uniform interval prime estimate to the prime-factor count of the
binomial product. The lower length and logarithm bounds are supplied for every multiplier. -/
theorem choose_card_le_of_uniform_windows {k u t : ℕ} {h₀ L : ℝ} (hku : k ≤ u) (ht : 0 < t)
    (htk : t ≤ k) (hL : 0 < L) (hn : ¬ HasLargeFactor k u t)
    (hcount : ∀ h ≥ h₀, ∀ x : ℝ, 0 ≤ x →
      ((primesRealIoc x (x + h)).card : ℝ) ≤ 5 * h / Real.log h)
    (hshort : ∀ j ∈ divisorIndices k u t, h₀ ≤ (t : ℝ) / j ∧ L ≤ Real.log ((t : ℝ) / j)) :
    (#((u + t).choose t).primeFactors : ℝ) ≤ ((Nat.primesLE t).card : ℝ) +
      (5 * (t : ℝ) / L) * (1 + Real.log (2 * (k : ℝ) / t)) := by
  have hk : 0 < k := ht.trans_le htk
  have h := choose_primeFactors_card_from_windows hk ht hn
  have hc : (#((u + t).choose t).primeFactors : ℝ) ≤ ((Nat.primesLE t).card : ℝ) +
      ∑ j ∈ divisorIndices k u t,
        ((primesRealIoc ((u : ℝ) / j) ((u : ℝ) / j + (t : ℝ) / j)).card : ℝ) := by
    exact_mod_cast h
  refine hc.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ j ∈ divisorIndices k u t, (5 * (t : ℝ) / L) * (j : ℝ)⁻¹ := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hj0, hLj⟩ := hshort j hj
      calc
        _ ≤ 5 * ((t : ℝ) / j) / Real.log ((t : ℝ) / j) :=
          hcount _ hj0 _ (by positivity)
        _ ≤ 5 * ((t : ℝ) / j) / L :=
          div_le_div_of_nonneg_left (by positivity) hL hLj
        _ = _ := by simp only [div_eq_mul_inv]; ring
    _ = (5 * (t : ℝ) / L) * ∑ j ∈ divisorIndices k u t, (j : ℝ)⁻¹ := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_divisorIndices_le hku ht htk) (by positivity)

#print axioms choose_primeFactors_card_from_windows
#print axioms sum_inv_divisorIndices_le
#print axioms choose_card_le_of_uniform_windows

end Erdos961Gap
