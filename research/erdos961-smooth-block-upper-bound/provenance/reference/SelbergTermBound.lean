import Mathlib.NumberTheory.SelbergSieve

/-! A bound on the mass of the multiples of a divisor in the truncated Selberg sum. -/

open Finset

namespace SelbergWeights

/-- The mass of multiples of `d` in the truncated Selberg sum is at most `ν(d)` times
the full mass. -/
theorem sum_selbergTerms_multiples_le (s : BoundingSieve) {z d : ℕ}
    (hd : d ∈ s.prodPrimes.divisors.filter (· ≤ z)) :
    (∑ r ∈ (s.prodPrimes.divisors.filter (· ≤ z)).filter (d ∣ ·), s.selbergTerms r) ≤
      s.nu d * ∑ r ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms r := by
  classical
  let T := s.prodPrimes.divisors.filter (· ≤ z)
  let U := T.filter (d ∣ ·)
  let productMap (x : ℕ × ℕ) := (x.1 / d) * x.2
  change (∑ r ∈ U, s.selbergTerms r) ≤ s.nu d * ∑ r ∈ T, s.selbergTerms r
  have hP0 := BoundingSieve.prodPrimes_ne_zero (s := s)
  have hTdvd {r : ℕ} (hr : r ∈ T) : r ∣ s.prodPrimes :=
    Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
  have hdP := hTdvd hd
  have hCoprime {r : ℕ} (hr : r ∈ U) : (r / d).Coprime d := by
    obtain ⟨hrT, hrd⟩ := Finset.mem_filter.mp hr
    apply Nat.coprime_of_squarefree_mul
    rw [Nat.div_mul_cancel hrd]
    exact BoundingSieve.squarefree_of_dvd_prodPrimes (hTdvd hrT)
  have hGcd {r f : ℕ} (hr : r ∈ U) (hf : f ∈ d.divisors) : ((r / d) * f).gcd d = f :=
    Nat.gcd_mul_of_coprime_of_dvd (hCoprime hr) (Nat.dvd_of_mem_divisors hf)
  have hInj : Set.InjOn productMap ↑(U ×ˢ d.divisors) := by
    rintro ⟨r, f⟩ hx ⟨r', f'⟩ hy he
    obtain ⟨hr, hf⟩ := Finset.mem_product.mp hx
    obtain ⟨hr', hf'⟩ := Finset.mem_product.mp hy
    change (r / d) * f = (r' / d) * f' at he
    have hff : f = f' := by
      simpa only [hGcd hr hf, hGcd hr' hf'] using congrArg (fun n => Nat.gcd n d) he
    subst f'
    have hfpos := Nat.pos_of_ne_zero
      (ne_zero_of_dvd_ne_zero (Nat.mem_divisors.mp hf).2 (Nat.dvd_of_mem_divisors hf))
    have hqq : r / d = r' / d := Nat.mul_right_cancel hfpos he
    have hrr : r = r' := by
      simpa only [Nat.div_mul_cancel (Finset.mem_filter.mp hr).2,
        Nat.div_mul_cancel (Finset.mem_filter.mp hr').2] using congrArg (fun n => n * d) hqq
    exact Prod.ext hrr rfl
  have hImage : (U ×ˢ d.divisors).image productMap ⊆ T := by
    intro n hn
    obtain ⟨⟨r, f⟩, hx, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hr, hf⟩ := Finset.mem_product.mp hx
    obtain ⟨hrT, hrd⟩ := Finset.mem_filter.mp hr
    have hrP := hTdvd hrT
    have hrpos := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP0 hrP)
    have hprod : (r / d) * f ∣ r := calc
      _ ∣ (r / d) * d := Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hf)
      _ = r := Nat.div_mul_cancel hrd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hprod.trans hrP, hP0⟩,
      (Nat.le_of_dvd hrpos hprod).trans (Finset.mem_filter.mp hrT).2⟩
  have hSumDivisors : (∑ f ∈ d.divisors, s.selbergTerms f) = s.selbergTerms d * (s.nu d)⁻¹ := by
    rw [← Nat.divisors_filter_dvd_of_dvd hP0 hdP, Finset.sum_filter]
    exact BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP
  have hMult := BoundingSieve.selbergTerms_isMultiplicative (s := s)
  have hInner {r : ℕ} (hr : r ∈ U) :
      (∑ f ∈ d.divisors, s.selbergTerms ((r / d) * f)) = s.selbergTerms r * (s.nu d)⁻¹ := calc
    _ = s.selbergTerms (r / d) * ∑ f ∈ d.divisors, s.selbergTerms f := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f hf =>
        hMult.map_mul_of_coprime ((hCoprime hr).of_dvd_right (Nat.dvd_of_mem_divisors hf))
    _ = _ := by
      rw [hSumDivisors, ← mul_assoc, ← hMult.map_mul_of_coprime (hCoprime hr),
        Nat.div_mul_cancel (Finset.mem_filter.mp hr).2]
  have hBound : (∑ r ∈ U, s.selbergTerms r) / s.nu d ≤ ∑ r ∈ T, s.selbergTerms r := calc
    _ = ∑ r ∈ U, ∑ f ∈ d.divisors, s.selbergTerms ((r / d) * f) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r hr => (hInner hr).symm
    _ = ∑ n ∈ (U ×ˢ d.divisors).image productMap, s.selbergTerms n := by
      rw [Finset.sum_image hInj, Finset.sum_product]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hImage fun r hr _ =>
      (BoundingSieve.selbergTerms_pos (hTdvd hr)).le
  rw [mul_comm (s.nu d)]
  exact (div_le_iff₀ (BoundingSieve.nu_pos_of_dvd_prodPrimes hdP)).mp hBound

end SelbergWeights

#print axioms SelbergWeights.sum_selbergTerms_multiples_le
