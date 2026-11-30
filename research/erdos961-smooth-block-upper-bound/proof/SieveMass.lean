import Mathlib

/-! The dimension-one sieve and an elementary logarithmic lower bound on its mass. -/

open Finset ArithmeticFunction

namespace Erdos961Gap

private noncomputable def reciprocalDensity : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors fun p : ℕ => (p : ℝ)⁻¹

private lemma reciprocalDensity_prime {p : ℕ} (hp : p.Prime) :
    reciprocalDensity p = (p : ℝ)⁻¹ := by
  simp [reciprocalDensity, hp.ne_zero, hp.primeFactors]

/-- An interval of exactly H natural numbers with S the product of all primes up to z. -/
noncomputable def intervalSieve (u H z : ℕ) : BoundingSieve where
  support := Ioc u (u + H)
  prodPrimes := primorial z
  prodPrimes_squarefree := squarefree_primorial z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := H
  nu := reciprocalDensity
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro p hp _
    rw [reciprocalDensity_prime hp]
    exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp _
    rw [reciprocalDensity_prime hp, ← one_div]
    exact (div_lt_one (by exact_mod_cast hp.pos)).2 (by exact_mod_cast hp.one_lt)

def intervalCutoff (z : ℕ) : Finset ℕ := (primorial z).divisors.filter (· ≤ z)

noncomputable def intervalMass (u H z : ℕ) : ℝ :=
  ∑ d ∈ intervalCutoff z, (intervalSieve u H z).selbergTerms d

theorem intervalSieve_nu {u H z d : ℕ} (hd : d ∣ primorial z) :
    (intervalSieve u H z).nu d = (d : ℝ)⁻¹ := by
  have hsf := (squarefree_primorial z).squarefree_of_dvd hd
  change reciprocalDensity d = _
  rw [reciprocalDensity, ArithmeticFunction.prodPrimeFactors_apply hsf.ne_zero,
    prod_inv_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]

private theorem intervalSieve_term_ge {u H z d : ℕ} (hd : d ∣ primorial z) :
    (d : ℝ)⁻¹ ≤ (intervalSieve u H z).selbergTerms d := by
  let s := intervalSieve u H z
  rw [s.selbergTerms_apply, intervalSieve_nu hd]
  apply le_mul_of_one_le_right (by positivity)
  apply one_le_prod
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpD := (Nat.dvd_of_mem_primeFactors hp).trans hd
  have hν := s.nu_lt_one_of_prime p hp' hpD
  have hν0 := s.nu_pos_of_prime p hp' hpD
  change 1 ≤ (1 - s.nu p)⁻¹
  rw [← one_div]
  exact (le_div_iff₀ (sub_pos.mpr hν)).2 (by linarith)

private theorem sum_inv_sq_le (z : ℕ) (hz : 1 ≤ z) :
    (∑ n ∈ Icc 1 z, ((n : ℝ) ^ 2)⁻¹) ≤ 2 - (z : ℝ)⁻¹ := by
  induction z, hz using Nat.le_induction with
  | base => norm_num
  | succ z hz ih =>
    rw [show Icc 1 z.succ = insert z.succ (Icc 1 z) by ext n; simp; omega,
      sum_insert (by simp), Nat.cast_succ]
    have hz0 : (0 : ℝ) < z := by exact_mod_cast hz
    have hstep : (((z : ℝ) + 1) ^ 2)⁻¹ ≤ (z : ℝ)⁻¹ - ((z : ℝ) + 1)⁻¹ := by
      calc
        _ ≤ ((z : ℝ) * ((z : ℝ) + 1))⁻¹ := by
          rw [← one_div, ← one_div]
          apply div_le_div_of_nonneg_left zero_le_one (by positivity)
          nlinarith
        _ = _ := by field_simp [hz0.ne', (by positivity : (0 : ℝ) < (z : ℝ) + 1).ne']; ring
    linarith only [hstep, ih]

theorem intervalMass_ge (u H z : ℕ) (hz : 1 ≤ z) :
    Real.log ((z : ℝ) + 1) ≤ 2 * intervalMass u H z := by
  classical
  let P := intervalCutoff z ×ˢ Icc 1 z
  let f (v : ℕ × ℕ) := v.2 ^ 2 * v.1
  have hcover : Icc 1 z ⊆ P.image f := by
    intro n hn
    obtain ⟨hn0, hnz⟩ := mem_Icc.mp hn
    obtain ⟨d, a, hd0, ha0, heq, hsf⟩ := Nat.sq_mul_squarefree_of_pos hn0
    have hdn : d ≤ n := Nat.le_of_dvd hn0 <| by rw [← heq]; exact dvd_mul_left _ _
    have han : a ≤ n := Nat.le_of_dvd hn0 <| by
      rw [← heq, pow_two, mul_assoc]
      exact dvd_mul_right _ _
    have hdz := hdn.trans hnz
    have hdp := hsf.dvd_primorial.trans (primorial_dvd_primorial hdz)
    refine mem_image.mpr ⟨(d, a), mem_product.mpr ⟨?_, mem_Icc.mpr ⟨ha0, han.trans hnz⟩⟩, heq⟩
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdp, primorial_ne_zero z⟩, hdz⟩
  have h1 : (∑ n ∈ Icc 1 z, (n : ℝ)⁻¹) ≤ ∑ v ∈ P, ((f v : ℕ) : ℝ)⁻¹ :=
    (sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity).trans
      (sum_image_le_of_nonneg fun _ _ => by positivity)
  have heq : (∑ v ∈ P, ((f v : ℕ) : ℝ)⁻¹) =
      (∑ d ∈ intervalCutoff z, (d : ℝ)⁻¹) * ∑ a ∈ Icc 1 z, ((a : ℝ) ^ 2)⁻¹ := by
    simp only [P, sum_product, f, Nat.cast_mul, Nat.cast_pow, mul_inv_rev, mul_sum, sum_mul]
    rw [sum_comm]
  have hd : (∑ d ∈ intervalCutoff z, (d : ℝ)⁻¹) ≤ intervalMass u H z :=
    sum_le_sum fun d hd => intervalSieve_term_ge
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
  have ht : (∑ a ∈ Icc 1 z, ((a : ℝ) ^ 2)⁻¹) ≤ 2 :=
    (sum_inv_sq_le z hz).trans (sub_le_self _ (by positivity))
  calc
    _ ≤ ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add,
        Nat.cast_one] using log_add_one_le_harmonic z
    _ ≤ _ := h1
    _ = _ := heq
    _ ≤ intervalMass u H z * 2 := mul_le_mul hd ht (by positivity)
      ((sum_nonneg fun _ _ => by positivity).trans hd)
    _ = _ := mul_comm _ _

#print axioms intervalSieve_nu
#print axioms intervalMass_ge

end Erdos961Gap
