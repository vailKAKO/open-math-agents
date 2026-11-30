import SieveWeights
import SieveMass

/-! A location-uniform prime upper bound from the dimension-one Selberg sieve. -/

open Finset Filter
open scoped Topology Asymptotics

namespace Erdos961Gap

/-- Count multiples in the half-open interval by dividing each multiple by d. -/
theorem card_multiples_Ioc (u H d : ℕ) (hd : 0 < d) :
    #((Ioc u (u + H)).filter (d ∣ ·)) = (u + H) / d - u / d := by
  rw [← Nat.card_Ioc]
  symm
  refine card_bij (fun j _ => j * d) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp hl,
      (Nat.le_div_iff_mul_le hd).mp hr⟩, dvd_mul_left d j⟩
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_right hd hij
  · intro n hn
    obtain ⟨hn, hdvd⟩ := mem_filter.mp hn
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hn
    have he := Nat.div_mul_cancel hdvd
    refine ⟨n / d, mem_Ioc.mpr ⟨?_, ?_⟩, he⟩
    · exact (Nat.div_lt_iff_lt_mul hd).mpr (by simpa only [he] using hl)
    · exact (Nat.le_div_iff_mul_le hd).mpr (by simpa only [he] using hr)

theorem abs_multiples_Ioc_error (u H d : ℕ) (hd : 0 < d) :
    |(#((Ioc u (u + H)).filter (d ∣ ·)) : ℝ) - (H : ℝ) / d| ≤ 1 := by
  have hdiv (n : ℕ) : ⌊(n : ℝ) / d⌋₊ = n / d := by
    rw [Nat.floor_div_natCast, Nat.floor_natCast]
  have hlow (n : ℕ) : (n / d : ℕ) ≤ (n : ℝ) / d := by
    rw [← hdiv n]
    exact Nat.floor_le (by positivity)
  have hup (n : ℕ) : (n : ℝ) / d < (n / d : ℕ) + 1 := by
    rw [← hdiv n]
    exact Nat.lt_floor_add_one _
  rw [card_multiples_Ioc u H d hd, Nat.cast_sub (Nat.div_le_div_right (by omega)),
    abs_le]
  have h₁ := hlow (u + H)
  have h₂ := hup (u + H)
  rw [Nat.cast_add, add_div] at h₁ h₂
  rw [show (((u + H) / d : ℕ) : ℝ) - ((u / d : ℕ) : ℝ) - (H : ℝ) / d =
    ((((u + H) / d : ℕ) : ℝ) - ((u : ℝ) / d + (H : ℝ) / d)) +
      ((u : ℝ) / d - ((u / d : ℕ) : ℝ)) by ring]
  have hleft : (-1 : ℝ) ≤ (((u + H) / d : ℕ) : ℝ) - ((u : ℝ) / d + (H : ℝ) / d) := by
    apply le_sub_iff_add_le.mpr
    calc
      _ ≤ -1 + ((((u + H) / d : ℕ) : ℝ) + 1) := add_le_add le_rfl h₂.le
      _ = _ := by ring
  have hright : (u : ℝ) / d - ((u / d : ℕ) : ℝ) ≤ 1 := by
    apply sub_le_iff_le_add.mpr
    simpa only [add_comm] using (hup u).le
  constructor
  · simpa only [add_zero] using add_le_add hleft (sub_nonneg.mpr (hlow u))
  · simpa only [zero_add] using add_le_add (sub_nonpos.mpr h₁) hright

private theorem square_sum_eq (F S : Finset ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ F, (∑ d ∈ S, if d ∣ n then w d else 0) ^ 2) =
      ∑ d ∈ S, ∑ e ∈ S, w d * w e * ((F.filter (d.lcm e ∣ ·)).card : ℝ) := by
  calc
    _ = ∑ n ∈ F, ∑ d ∈ S, ∑ e ∈ S, if d.lcm e ∣ n then w d * w e else 0 := by
      apply sum_congr rfl
      intro n _
      rw [pow_two, sum_mul]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      simp only [Nat.lcm_dvd_iff]
      split_ifs <;> simp_all
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- Every prime above the sieve level contributes a unit weight. The error bound is
uniform over the left endpoint and the small primes cost at most z more. -/
theorem primeCount_Ioc_upper (u H z : ℕ) (hz : 1 ≤ z) :
    ((Ioc u (u + H)).filter Nat.Prime).card ≤
      (z : ℝ) + 2 * (H : ℝ) / Real.log ((z : ℝ) + 1) + (z : ℝ)^2 := by
  let F := Ioc u (u + H)
  let S := intervalCutoff z
  let s := intervalSieve u H z
  let G := intervalMass u H z
  obtain ⟨w, hw, hbound, hform⟩ := SelbergWeights.exists_bounded_weights s hz
  change (∑ d ∈ S, ∑ e ∈ S, w d * w e * s.nu (d.lcm e)) = 1 / G at hform
  have hSone : 1 ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨one_dvd _, primorial_ne_zero _⟩, hz⟩
  have hSd {d : ℕ} (hd : d ∈ S) : d ∣ primorial z :=
    Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
  have hSsub : S ⊆ Icc 1 z := fun d hd =>
    mem_Icc.mpr ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (primorial_ne_zero z) (hSd hd)),
      (mem_filter.mp hd).2⟩
  have hcard : S.card ≤ z := (card_le_card hSsub).trans (by rw [Nat.card_Icc]; omega)
  have hSmall : (∑ n ∈ F, if n ≤ z then (1 : ℝ) else 0) ≤ z := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    have hsubset : F.filter (· ≤ z) ⊆ Icc 1 z := by
      intro n hn
      have h' := mem_filter.mp hn
      exact mem_Icc.mpr ⟨by have := (mem_Ioc.mp h'.1).1; omega, h'.2⟩
    exact_mod_cast (card_le_card hsubset).trans (by rw [Nat.card_Icc]; omega)
  have hwS {p : ℕ} (hp : p.Prime) (hpz : z < p) :
      ∑ d ∈ S, (if d ∣ p then w d else 0) = 1 := by
    rw [sum_eq_single 1, if_pos (one_dvd p), hw]
    · intro d hd hne
      apply if_neg
      intro hdp
      rcases (Nat.dvd_prime hp).mp hdp with he | he
      · exact hne he
      · have hdle := (mem_Icc.mp (hSsub hd)).2
        omega
    · intro h
      exact (h hSone).elim
  have hRaw : ((F.filter Nat.Prime).card : ℝ) ≤
      ∑ n ∈ F, ((if n ≤ z then 1 else 0) +
        (∑ d ∈ S, if d ∣ n then w d else 0)^2) := by
    rw [show ((F.filter Nat.Prime).card : ℝ) = ∑ n ∈ F, if n.Prime then 1 else 0 by
      rw [← sum_filter]; simp]
    apply sum_le_sum
    intro n _
    by_cases hp : n.Prime
    · by_cases hsmall : n ≤ z
      · rw [if_pos hp, if_pos hsmall]
        linarith [sq_nonneg (∑ d ∈ S, if d ∣ n then w d else 0)]
      · simp [hp, hsmall, hwS hp (lt_of_not_ge hsmall)]
    · simp only [hp, if_false]
      positivity
  have hPair {d e : ℕ} (hd : d ∈ S) (he : e ∈ S) :
      w d * w e * ((F.filter (d.lcm e ∣ ·)).card : ℝ) ≤
        (H : ℝ) * (w d * w e * s.nu (d.lcm e)) + 1 := by
    have hD := Nat.lcm_dvd_iff.mpr ⟨hSd hd, hSd he⟩
    have hl : 0 < d.lcm e := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (primorial_ne_zero z) hD)
    have herror :
        |((F.filter (d.lcm e ∣ ·)).card : ℝ) - (H : ℝ) * s.nu (d.lcm e)| ≤ 1 := by
      change |_ - (H : ℝ) * (intervalSieve u H z).nu (d.lcm e)| ≤ 1
      rw [intervalSieve_nu hD, ← div_eq_mul_inv]
      exact abs_multiples_Ioc_error u H _ hl
    have hb : |w d * w e| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (hbound d) (abs_nonneg _) (hbound e)
    have h : w d * w e *
        (((F.filter (d.lcm e ∣ ·)).card : ℝ) - (H : ℝ) * s.nu (d.lcm e)) ≤ 1 :=
      (le_abs_self (w d * w e *
        (((F.filter (d.lcm e ∣ ·)).card : ℝ) - (H : ℝ) * s.nu (d.lcm e)))).trans
        (by rw [abs_mul]; exact mul_le_one₀ hb (abs_nonneg _) herror)
    nlinarith only [h]
  have hQ : (∑ n ∈ F, (∑ d ∈ S, if d ∣ n then w d else 0) ^ 2) ≤ (H : ℝ) / G + (z : ℝ)^2 := by
    rw [square_sum_eq]
    calc
      _ ≤ ∑ d ∈ S, ∑ e ∈ S, ((H : ℝ) * (w d * w e * s.nu (d.lcm e)) + 1) :=
        sum_le_sum fun d hd => sum_le_sum fun e he => hPair hd he
      _ = (H : ℝ) * (∑ d ∈ S, ∑ e ∈ S, w d * w e * s.nu (d.lcm e)) + (S.card : ℝ)^2 := by
        simp_rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, pow_two]
      _ ≤ _ := by
        rw [hform, mul_one_div]
        gcongr
  have hlog : 0 < Real.log ((z : ℝ) + 1) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ z := by exact_mod_cast hz
    linarith
  have hG := intervalMass_ge u H z hz
  have hG0 : 0 < G := by dsimp [G]; linarith
  have hmain : (H : ℝ) / G ≤ 2 * (H : ℝ) / Real.log ((z : ℝ) + 1) := by
    apply (div_le_div_iff₀ hG0 hlog).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (show Real.log ((z : ℝ) + 1) ≤ 2 * G from hG)
      (Nat.cast_nonneg H)]
  rw [sum_add_distrib] at hRaw
  linarith only [hRaw, hSmall, hQ, hmain]

#print axioms card_multiples_Ioc
#print axioms abs_multiples_Ioc_error
#print axioms primeCount_Ioc_upper

end Erdos961Gap
