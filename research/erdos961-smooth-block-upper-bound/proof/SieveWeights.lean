import Mathlib

/-! The generic optimal Selberg weights, extracted from the number lane's checked pair-sieve
development. The multiple-mass bound is from the SelbergTermBound auxiliary. This module
depends only on Mathlib and is independent of any registered pair-sieve target. -/

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace SelbergWeights

private def cutoff (s : BoundingSieve) (z : ℕ) : Finset ℕ := s.prodPrimes.divisors.filter (· ≤ z)

private theorem mem_cutoff {s : BoundingSieve} {z d : ℕ} :
    d ∈ cutoff s z ↔ d ∣ s.prodPrimes ∧ d ≤ z := by
  simp [cutoff, Nat.mem_divisors, s.prodPrimes_ne_zero]

private noncomputable def sieveMass (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ d ∈ cutoff s z, s.selbergTerms d

private theorem sieveMass_pos {s : BoundingSieve} {z : ℕ} (hz : 1 ≤ z) : 0 < sieveMass s z := by
  have hm : 1 ∈ cutoff s z := mem_cutoff.mpr ⟨one_dvd _, hz⟩
  exact (s.selbergTerms_pos (one_dvd _)).trans_le
    (single_le_sum (fun _ hd => (s.selbergTerms_pos (mem_cutoff.mp hd).1).le) hm)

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

private noncomputable def multipleMass (s : BoundingSieve) (z d : ℕ) : ℝ :=
  ∑ r ∈ cutoff s z, if d ∣ r then s.selbergTerms r else 0

private noncomputable def optimalWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  ((μ d : ℝ) * multipleMass s z d / sieveMass s z) / s.nu d

private theorem optimalWeight_off {s : BoundingSieve} {z d : ℕ} (hd : d ∉ cutoff s z) :
    optimalWeight s z d = 0 := by
  have hzero : multipleMass s z d = 0 := sum_eq_zero fun r hr => by
    have hrP := (mem_cutoff.mp hr).1
    have hr0 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hrP)
    have hnd : ¬d ∣ r := fun h => hd (mem_cutoff.mpr ⟨h.trans hrP,
      (Nat.le_of_dvd hr0 h).trans (mem_cutoff.mp hr).2⟩)
    simp [hnd]
  simp [optimalWeight, hzero]

private theorem optimalWeight_one {s : BoundingSieve} {z : ℕ} (hz : 1 ≤ z) :
    optimalWeight s z 1 = 1 := by
  have hmass : (∑ d ∈ cutoff s z, s.selbergTerms d) ≠ 0 := (sieveMass_pos (s := s) hz).ne'
  simp [optimalWeight, multipleMass, sieveMass, hmass, s.nu_mult.map_one]

private theorem abs_optimalWeight_le {s : BoundingSieve} {z : ℕ} (hz : 1 ≤ z) (d : ℕ) :
    |optimalWeight s z d| ≤ 1 := by
  by_cases hd : d ∈ cutoff s z
  · have hdP := (mem_cutoff.mp hd).1
    have hpos := s.nu_pos_of_dvd_prodPrimes hdP
    have hmass := sieveMass_pos (s := s) hz
    have hnonneg : 0 ≤ multipleMass s z d := by
      rw [multipleMass, ← sum_filter]
      exact sum_nonneg fun r hr => (s.selbergTerms_pos (mem_cutoff.mp (mem_filter.mp hr).1).1).le
    have hbound : multipleMass s z d ≤ s.nu d * sieveMass s z := by
      rw [multipleMass, ← sum_filter]
      exact sum_selbergTerms_multiples_le s hd
    have hmu : |(μ d : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hdP)
    rw [optimalWeight, abs_div, abs_div, abs_mul, hmu, one_mul, abs_of_nonneg hnonneg,
      abs_of_pos hmass, abs_of_pos hpos, div_le_iff₀ hpos, one_mul, div_le_iff₀ hmass]
    exact hbound
  · simp [optimalWeight_off hd]

private theorem sum_moebius {n : ℕ} : (∑ e ∈ n.divisors, (μ e : ℝ)) = if n = 1 then 1 else 0 := by
  calc
    _ = ((ζ : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ)) n := by
      simpa only [ArithmeticFunction.intCoe_apply] using
        (ArithmeticFunction.coe_zeta_mul_apply (f := (μ : ArithmeticFunction ℝ)) (x := n)).symm
    _ = _ := by rw [ArithmeticFunction.coe_zeta_mul_coe_moebius, ArithmeticFunction.one_apply]

private theorem moebius_slice {f r : ℕ} (hr : Squarefree r) :
    ∑ d ∈ r.divisors.filter (f ∣ ·), (μ d : ℝ) = if f = r then (μ f : ℝ) else 0 := by
  by_cases hf : f ∣ r
  · have hf0 : 0 < f := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hr.ne_zero hf)
    have hfr : f * (r / f) = r := Nat.mul_div_cancel' hf
    have hq0 : r / f ≠ 0 := right_ne_zero_of_mul (hfr ▸ hr.ne_zero)
    have hc : f.Coprime (r / f) := Nat.coprime_of_squarefree_mul (by rwa [hfr])
    have hmap (e : ℕ) (he : e ∈ (r / f).divisors) : f * e ∈ r.divisors.filter (f ∣ ·) := by
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hr.ne_zero⟩, Nat.dvd_mul_right _ _⟩
      rw [← hfr]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors he)
    have hs : (∑ d ∈ r.divisors.filter (f ∣ ·), (μ d : ℝ)) =
        ∑ e ∈ (r / f).divisors, (μ (f * e) : ℝ) := by
      symm
      refine sum_bij (fun e _ => f * e) hmap (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hf0 he) ?_ ?_
      · intro d hd
        obtain ⟨hd', hfd⟩ := mem_filter.mp hd
        refine ⟨d / f, Nat.mem_divisors.mpr ⟨?_, hq0⟩, Nat.mul_div_cancel' hfd⟩
        exact (Nat.dvd_div_iff_mul_dvd hf).mpr (by
          rw [Nat.mul_div_cancel' hfd]
          exact Nat.dvd_of_mem_divisors hd')
      · intro e he
        rfl
    have hm (e : ℕ) (he : e ∈ (r / f).divisors) : (μ (f * e) : ℝ) = (μ f : ℝ) * (μ e : ℝ) := by
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (hc.of_dvd_right (Nat.dvd_of_mem_divisors he))
    have heq : r / f = 1 ↔ f = r := by
      constructor
      · intro he
        simpa [he] using hfr
      · rintro rfl
        exact Nat.div_self hf0
    rw [hs, sum_congr rfl hm, ← mul_sum, sum_moebius]
    simp [heq, mul_ite]
  · have he : f ≠ r := fun e => hf (e ▸ dvd_rfl)
    rw [if_neg he]
    exact sum_eq_zero fun d hd => (hf ((mem_filter.mp hd).2.trans
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1))).elim

private theorem optimalWeight_transform (s : BoundingSieve) (z f : ℕ) :
    (∑ d ∈ s.prodPrimes.divisors, if f ∣ d then s.nu d * optimalWeight s z d else 0) =
      if f ∈ cutoff s z then (μ f : ℝ) * s.selbergTerms f / sieveMass s z else 0 := by
  have hslice (r : ℕ) (hr : r ∈ cutoff s z) :
      (∑ d ∈ s.prodPrimes.divisors, if f ∣ d ∧ d ∣ r then (μ d : ℝ) else 0) =
        if f = r then (μ f : ℝ) else 0 := by
    have hrP := (mem_cutoff.mp hr).1
    rw [← sum_filter, show s.prodPrimes.divisors.filter (fun d => f ∣ d ∧ d ∣ r) =
      (s.prodPrimes.divisors.filter (· ∣ r)).filter (f ∣ ·) by ext d; simp only [mem_filter]; tauto,
      Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hrP]
    exact moebius_slice (s.squarefree_of_dvd_prodPrimes hrP)
  have hcancel (d : ℕ) (hd : d ∈ s.prodPrimes.divisors) :
      s.nu d * optimalWeight s z d = (μ d : ℝ) * multipleMass s z d / sieveMass s z := by
    unfold optimalWeight
    field_simp [(s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hd)).ne']
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors, if f ∣ d then (μ d : ℝ) * multipleMass s z d else 0) /
        sieveMass s z := by
      rw [sum_div]
      apply sum_congr rfl
      intro d hd
      by_cases h : f ∣ d <;> simp [h, hcancel d hd]
    _ = (∑ r ∈ cutoff s z, (if f = r then (μ f : ℝ) else 0) * s.selbergTerms r) /
        sieveMass s z := by
      congr 1
      simp_rw [multipleMass, mul_sum, ite_sum_zero, mul_ite, mul_zero, ← ite_and]
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      rw [← hslice r hr, sum_mul]
      simp_rw [ite_mul, zero_mul]
    _ = _ := by
      simp only [ite_mul, zero_mul, sum_ite_eq]
      by_cases hf : f ∈ cutoff s z <;> simp [hf]

private theorem mainSum_optimalWeight {s : BoundingSieve} {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (optimalWeight s z)) = 1 / sieveMass s z := by
  have hmass := (sieveMass_pos (s := s) hz).ne'
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  simp_rw [optimalWeight_transform]
  calc
    _ = ∑ f ∈ cutoff s z, (s.selbergTerms f)⁻¹ *
        ((μ f : ℝ) * s.selbergTerms f / sieveMass s z) ^ 2 := by
      rw [cutoff, sum_filter]
      apply sum_congr rfl
      intro f hf
      simp only [mem_filter, hf, true_and]
      by_cases h : f ≤ z <;> simp [h]
    _ = ∑ f ∈ cutoff s z, s.selbergTerms f / (sieveMass s z) ^ 2 := by
      apply sum_congr rfl
      intro f hf
      have hfP := (mem_cutoff.mp hf).1
      have hgn := (s.selbergTerms_pos hfP).ne'
      have hmu : (μ f : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hfP)
      rw [div_pow, mul_pow, hmu, one_mul]
      field_simp
    _ = _ := by
      rw [← sum_div, ← sieveMass]
      field_simp


/-- The bounded weights minimize the quadratic form on the truncated divisor support. -/
theorem exists_bounded_weights (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    ∃ w : ℕ → ℝ, w 1 = 1 ∧ (∀ d, |w d| ≤ 1) ∧
      (∑ d ∈ (s.prodPrimes.divisors.filter (· ≤ z)),
        ∑ e ∈ (s.prodPrimes.divisors.filter (· ≤ z)), w d * w e * s.nu (d.lcm e)) =
        1 / (∑ d ∈ (s.prodPrimes.divisors.filter (· ≤ z)), s.selbergTerms d) := by
  let w := optimalWeight s z
  refine ⟨w, optimalWeight_one hz, abs_optimalWeight_le hz, ?_⟩
  change (∑ d ∈ cutoff s z, ∑ e ∈ cutoff s z, w d * w e * s.nu (d.lcm e)) =
    1 / sieveMass s z
  rw [← mainSum_optimalWeight (s := s) hz]
  rw [s.mainSum_lambdaSquared_eq_sum_sum_mul w]
  have heq (d e : ℕ) (hd : d ∈ s.prodPrimes.divisors) (he : e ∈ s.prodPrimes.divisors) :
      s.nu d * w d * s.nu e * w e * (s.nu (d.gcd e))⁻¹ =
        w d * w e * s.nu (d.lcm e) := by
    have hne := (s.nu_pos_of_dvd_prodPrimes ((Nat.gcd_dvd_left d e).trans
      (Nat.dvd_of_mem_divisors hd))).ne'
    rw [s.nu_mult.map_lcm hne, div_eq_mul_inv]
    ring
  simp_rw [cutoff, sum_filter]
  apply sum_congr rfl
  intro d hd
  by_cases hdz : d ≤ z
  · simp only [hdz, if_true]
    apply sum_congr rfl
    intro e he
    by_cases hez : e ≤ z
    · simpa only [hez, if_true] using (heq d e hd he).symm
    · have hzero : w e = 0 := optimalWeight_off (by
        intro h
        exact hez (mem_cutoff.mp h).2)
      simp [hez, hzero]
  · have hzero : w d = 0 := optimalWeight_off (by
        intro h
        exact hdz (mem_cutoff.mp h).2)
    simp [hdz, hzero]

#print axioms exists_bounded_weights

end SelbergWeights
