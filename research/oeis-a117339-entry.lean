import OMAReductions.R_oeis_a117339_R1

/-!
# Quantitative entry bounds for the A117339 recurrence

Source problem: https://oeis.org/A117339
Original entry proof: @ehsanmok. Reworked descent and quantitative bounds:
@vailKAKO with Codex. SPDX-License-Identifier: Apache-2.0.

For positive seeds, three consecutive composite sums contract the pair maximum
by at least a factor of 5/6 unless the pair is fixed. Consequently a fixed power
of two pair or an increasing prime pair is reached in at most
12 * (Nat.log2 (max a b) + 1) steps.

This is a partial result. It does not establish eventual periodicity: growth
between increasing prime pairs is not controlled here. No novelty claim is made.
The imported reduction supplies only definitions and the proved shift identity;
the three axiom reports below audit the actual theorem dependencies.
-/

open OMA.S_oeis_a117339
open OMA.R_oeis_a117339_R1

namespace OMA.A117339

def Good (x y : ℕ) : Prop :=
  (x = y ∧ reduceSum (x + y) = x ∧ ∃ e : ℕ, 0 < e ∧ x = 2 ^ e) ∨
    (0 < x ∧ x < y ∧ y.Prime)

lemma reduction (s : ℕ) (hs : 2 ≤ s) :
    (s.Prime ∧ reduceSum s = s) ∨
    (¬ s.Prime ∧ ∃ p, p.Prime ∧ reduceSum s * p = s ∧
      ∀ q, q.Prime → q ∣ s → q ≤ p) := by
  by_cases hp : s.Prime
  · exact Or.inl ⟨hp, by simp [reduceSum, hp]⟩
  have hne : s.primeFactorsList ≠ [] := by
    simpa [Nat.primeFactorsList_eq_nil] using (show s ≠ 0 ∧ s ≠ 1 by omega)
  have hm := List.getLast_mem hne
  refine Or.inr ⟨hp, s.primeFactorsList.getLast hne,
    Nat.prime_of_mem_primeFactorsList hm, ?_, ?_⟩
  · simpa [reduceSum, hp, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne] using
      Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactorsList hm)
  · intro q hq hd
    exact (Nat.primeFactorsList_sorted s).pairwise.rel_getLast
      ((Nat.mem_primeFactorsList (by omega)).mpr ⟨hq, hd⟩)

lemma step (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    ((x + y).Prime ∧ reduceSum (x + y) = x + y) ∨ Good x y ∨
      (0 < reduceSum (x + y) ∧ reduceSum (x + y) < max x y) := by
  rcases reduction (x + y) (by omega) with h | ⟨hnp, p, hp, heq, hmax⟩
  · exact Or.inl h
  have hz : 0 < reduceSum (x + y) := by nlinarith
  have hb : 2 * reduceSum (x + y) ≤ x + y := by nlinarith [hp.two_le]
  by_cases hlt : reduceSum (x + y) < max x y
  · exact Or.inr (Or.inr ⟨hz, hlt⟩)
  have hxy : x = y := by omega
  have hr : reduceSum (x + y) = x := by omega
  have hp2 : p = 2 := by nlinarith
  have hpow : x = 2 ^ x.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd hx.ne' fun hq hd =>
      le_antisymm (hp2 ▸ hmax _ hq (dvd_add hd (hxy ▸ hd))) hq.two_le
  refine Or.inr (Or.inl (Or.inl ⟨hxy, hr, _, ?_, hpow⟩))
  by_contra h
  have hx1 : x = 1 := by simpa [show x.primeFactorsList.length = 0 by omega] using hpow
  exact hnp (by simpa [hx1, ← hxy] using Nat.prime_two)

lemma nearby_powers (c d : ℕ) (hc : ∃ i, c = 2 ^ i) (hd : ∃ j, d = 2 ^ j)
    (hcd : c < 2 * d) (hdc : d < 2 * c) : c = d := by
  obtain ⟨i, rfl⟩ := hc
  obtain ⟨j, rfl⟩ := hd
  rcases lt_trichotomy i j with h | rfl | h
  · have hg : 2 ^ (i + 1) ≤ 2 ^ j := by gcongr <;> omega
    rw [pow_succ] at hg
    omega
  · rfl
  · have hg : 2 ^ (j + 1) ≤ 2 ^ i := by gcongr <;> omega
    rw [pow_succ] at hg
    omega

lemma halves_fixed (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 2 * c = a + b) (hd : 2 * d = b + c)
    (hp : ∀ q, q.Prime → q ∣ a + b → q ≤ 2)
    (hq : ∀ q, q.Prime → q ∣ b + c → q ≤ 2) : a = b ∧ c = a := by
  have hc0 : 0 < c := by omega
  have hd0 : 0 < d := by omega
  have hcp : c = 2 ^ c.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd hc0.ne' fun hprime hdiv =>
      le_antisymm (hp _ hprime (hdiv.trans ⟨2, by omega⟩)) hprime.two_le
  have hdp : d = 2 ^ d.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd hd0.ne' fun hprime hdiv =>
      le_antisymm (hq _ hprime (hdiv.trans ⟨2, by omega⟩)) hprime.two_le
  have heq := nearby_powers c d ⟨_, hcp⟩ ⟨_, hdp⟩ (by omega) (by omega)
  omega

lemma three_step_contraction (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hfixed : ¬ (a = b ∧ reduceSum (a + b) = a))
    (h₁ : ¬ (a + b).Prime)
    (h₂ : ¬ (b + reduceSum (a + b)).Prime)
    (h₃ : ¬ (reduceSum (a + b) + reduceSum (b + reduceSum (a + b))).Prime) :
    6 * max (term a b 3) (term a b 4) ≤ 5 * max a b := by
  let c := reduceSum (a + b)
  let d := reduceSum (b + c)
  let e := reduceSum (c + d)
  obtain ⟨_, p, hp, hc, hmaxp⟩ :=
    (reduction (a + b) (by omega)).resolve_left (fun h => h₁ h.1)
  have hc0 : 0 < c := by dsimp [c]; nlinarith
  obtain ⟨_, q, hq, hd, hmaxq⟩ :=
    (reduction (b + c) (by omega)).resolve_left (fun h => h₂ h.1)
  have hd0 : 0 < d := by dsimp [d]; nlinarith
  obtain ⟨_, r, hr, he, _⟩ :=
    (reduction (c + d) (by omega)).resolve_left (fun h => h₃ h.1)
  change c * p = a + b at hc
  change d * q = b + c at hd
  change e * r = c + d at he
  have hpq : 3 ≤ p ∨ 3 ≤ q := by
    by_contra hn
    have hp2 : p = 2 := by have := hp.two_le; omega
    have hq2 : q = 2 := by have := hq.two_le; omega
    apply hfixed
    exact halves_fixed a b c d ha hb (by nlinarith) (by nlinarith)
      (by simpa [hp2] using hmaxp) (by simpa [hq2] using hmaxq)
  have hc2 : 2 * c ≤ a + b := by nlinarith [hp.two_le]
  have hd2 : 2 * d ≤ b + c := by nlinarith [hq.two_le]
  have he2 : 2 * e ≤ c + d := by nlinarith [hr.two_le]
  have haM := le_max_left a b
  have hbM := le_max_right a b
  change 6 * max d e ≤ 5 * max a b
  have h : 6 * d ≤ 5 * max a b ∧ 6 * e ≤ 5 * max a b := by
    rcases hpq with hp3 | hq3
    · have hc3 : 3 * c ≤ a + b := by nlinarith
      constructor <;> nlinarith
    · have hd3 : 3 * d ≤ b + c := by nlinarith
      constructor <;> nlinarith
  rcases le_total d e with hde | hed
  · simpa [max_eq_right hde] using h.2
  · simpa [max_eq_left hed] using h.1

lemma logarithmic_entry (k a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hbound : max a b * 5 ^ k < 6 ^ k) :
    ∃ i, i ≤ 3 * k ∧ Good (term a b i) (term a b (i + 1)) := by
  induction k generalizing a b with
  | zero => simp only [pow_zero, mul_one] at hbound; omega
  | succ k ih =>
    rcases step a b ha hb with h | h | hc
    · exact ⟨1, by omega, Or.inr ⟨hb, by simpa [term, h.2] using ha,
        by simpa [term, h.2] using h.1⟩⟩
    · exact ⟨0, by omega, h⟩
    · let c := reduceSum (a + b)
      let d := reduceSum (b + c)
      let e := reduceSum (c + d)
      rcases step b c hb hc.1 with h | h | hd
      · refine ⟨2, by omega, Or.inr ⟨hc.1, ?_, ?_⟩⟩
        · change c < d
          dsimp [d]; rw [h.2]; omega
        · change d.Prime
          dsimp [d]; simpa only [h.2] using h.1
      · exact ⟨1, by omega, h⟩
      · rcases step c d hc.1 hd.1 with h | h | he
        · refine ⟨3, by omega, Or.inr ⟨hd.1, ?_, ?_⟩⟩
          · change d < e
            dsimp [e]; rw [h.2]; omega
          · change e.Prime
            dsimp [e]; simpa only [h.2] using h.1
        · exact ⟨2, by omega, h⟩
        · have hn₁ : ¬ (a + b).Prime := by
            intro hp
            have hz : reduceSum (a + b) = a + b := by simp [reduceSum, hp]
            omega
          have hn₂ : ¬ (b + c).Prime := by
            intro hp
            have hz : reduceSum (b + c) = b + c := by simp [reduceSum, hp]
            omega
          have hn₃ : ¬ (c + d).Prime := by
            intro hp
            have hz : reduceSum (c + d) = c + d := by simp [reduceSum, hp]
            omega
          have hf : ¬ (a = b ∧ reduceSum (a + b) = a) := by omega
          have hcontract : 6 * max d e ≤ 5 * max a b :=
            three_step_contraction a b ha hb hf hn₁ hn₂ hn₃
          have hnew : max d e * 5 ^ k < 6 ^ k := by
            rw [pow_succ, pow_succ] at hbound
            have := Nat.mul_le_mul_right (5 ^ k) hcontract
            nlinarith
          obtain ⟨i, hi, hg⟩ := ih d e hd.1 he.1 hnew
          refine ⟨3 + i, by omega, ?_⟩
          change Good (term a b (3 + i)) (term a b (3 + (i + 1)))
          rw [← shift a b 3 i, ← shift a b 3 (i + 1)]
          exact hg

lemma entry_log2 (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ i, i ≤ 12 * ((max a b).log2 + 1) ∧
      Good (term a b i) (term a b (i + 1)) := by
  let t := (max a b).log2 + 1
  have hM : max a b < 2 ^ t := by
    simpa [t, Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (by omega : 1 < 2) (max a b)
  have hbase : 2 * 5 ^ 4 ≤ 6 ^ 4 := by norm_num
  have hp : 2 ^ t * 5 ^ (4 * t) ≤ 6 ^ (4 * t) := by
    simpa only [mul_pow, pow_mul] using Nat.pow_le_pow_left hbase t
  have hbound : max a b * 5 ^ (4 * t) < 6 ^ (4 * t) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hM (by positivity)) hp
  obtain ⟨i, hi, hg⟩ := logarithmic_entry (4 * t) a b ha hb hbound
  exact ⟨i, by dsimp [t] at hi; omega, hg⟩

end OMA.A117339

#print axioms OMA.A117339.three_step_contraction
#print axioms OMA.A117339.logarithmic_entry
#print axioms OMA.A117339.entry_log2
