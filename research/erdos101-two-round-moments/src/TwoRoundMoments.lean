import Mathlib
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Weighted sampling on finite anchors, for the Erdős 101 two-round extraction. -/

open Finset
open scoped BigOperators Classical

namespace Erdos101TwoRound

private noncomputable def hit {B : Type*} [DecidableEq B] {q : ℕ} [NeZero q] (S : Finset B)
    (χ : B → Fin q) : ℝ :=
  if ∀ a ∈ S, χ a = 0 then 1 else 0

private theorem hit_eq_prod {B : Type*} [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q]
    (S : Finset B) (χ : B → Fin q) :
    hit S χ = ∏ a : B, if a ∈ S then (if χ a = 0 then (1 : ℝ) else 0) else 1 := by
  classical
  have hfilter : (univ : Finset B).filter (· ∈ S) = S := by ext; simp
  rw [← Finset.prod_filter, hfilter]
  by_cases h : ∀ a ∈ S, χ a = 0
  · exact (if_pos h).trans (Finset.prod_eq_one fun a ha => if_pos (h a ha)).symm
  · push Not at h
    rcases h with ⟨a, ha, hχ⟩
    rw [hit, if_neg (fun hall => hχ (hall a ha)), Finset.prod_eq_zero ha (if_neg hχ)]

private theorem mean_hit {B : Type*} [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q] (S : Finset B) :
    (𝔼 χ : B → Fin q, hit S χ) = ((q : ℝ) ^ S.card)⁻¹ := by
  classical
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have product_mean (f : B → Fin q → ℝ) :
      (𝔼 χ : B → Fin q, ∏ a, f a (χ a)) = ∏ a : B, (∑ c : Fin q, f a c) / q := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      ← Fintype.prod_sum, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  simp_rw [hit_eq_prod]
  rw [product_mean (fun a c => if a ∈ S then (if c = 0 then (1 : ℝ) else 0) else 1)]
  have hf (a : B) :
      (∑ y : Fin q, if a ∈ S then (if y = 0 then (1 : ℝ) else 0) else 1) / q =
        if a ∈ S then (q : ℝ)⁻¹ else 1 := by
    by_cases h : a ∈ S <;> simp [h, hq, one_div]
  simp_rw [hf]
  have hfilter : (univ : Finset B).filter (· ∈ S) = S := by ext; simp
  rw [← Finset.prod_filter, hfilter, Finset.prod_const, inv_pow]

private theorem hit_mul {B : Type*} [DecidableEq B] {q : ℕ} [NeZero q] (S T : Finset B)
    (χ : B → Fin q) :
    hit S χ * hit T χ = hit (S ∪ T) χ := by
  classical
  have h : (∀ a ∈ S ∪ T, χ a = 0) ↔ (∀ a ∈ S, χ a = 0) ∧ (∀ a ∈ T, χ a = 0) := by
    simp only [mem_union, or_imp, forall_and]
  simp only [hit, h]
  split_ifs <;> simp_all

noncomputable def weight {B : Type*} [DecidableEq B] {q : ℕ} [NeZero q] (S : Finset B)
    (χ : B → Fin q) : ℝ :=
  (q : ℝ)^S.card * hit S χ

theorem mean_weight {B : Type*} [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q] (S : Finset B) :
    (𝔼 χ : B → Fin q, weight S χ) = 1 := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp [weight, ← Finset.mul_expect, mean_hit, hq]

theorem mean_weight_mul {B : Type*} [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q] (S T : Finset B) :
    (𝔼 χ : B → Fin q, weight S χ * weight T χ) = (q : ℝ) ^ (S ∩ T).card := by
  classical
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have h (χ : B → Fin q) : weight S χ * weight T χ =
      ((q : ℝ)^S.card * (q : ℝ)^T.card) * hit (S ∪ T) χ := by
    rw [weight, weight, ← hit_mul]
    ring
  simp_rw [h]
  rw [← Finset.mul_expect, mean_hit, ← pow_add, ← Finset.card_union_add_card_inter, pow_add]
  field_simp

theorem mean_square_deviation {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I]
    {q : ℕ} [NeZero q] (S : I → Finset B) :
    (𝔼 χ : B → Fin q, ((∑ i, weight (S i) χ) - (Fintype.card I : ℝ)) ^ 2) =
      ∑ i, ∑ j, ((q : ℝ) ^ (S i ∩ S j).card - 1) := by
  classical
  have hχ (χ : B → Fin q) :
      ((∑ i, weight (S i) χ) - (Fintype.card I : ℝ)) ^ 2 =
        ∑ i, ∑ j, (weight (S i) χ - 1) * (weight (S j) χ - 1) := by
    rw [← Finset.sum_mul_sum, ← pow_two]
    simp [Finset.sum_sub_distrib]
  simp_rw [hχ, Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hf (χ : B → Fin q) : (weight (S i) χ - 1) * (weight (S j) χ - 1) =
      weight (S i) χ * weight (S j) χ - weight (S i) χ - weight (S j) χ + 1 := by
    ring
  simp only [hf, Finset.expect_add_distrib, Finset.expect_sub_distrib, mean_weight_mul,
    mean_weight, Fintype.expect_const]
  ring

private theorem sum_covariance_le {B I : Type*} [DecidableEq B] [Fintype I] {q : ℕ} [NeZero q]
    (S : I → Finset B) (c k : ℕ) (hsize : ∀ i, (S i).card ≤ 8)
    (hlo : ∀ i, (univ.filter (fun j => (S i ∩ S j).Nonempty)).card ≤ c)
    (hhi : ∀ i, (univ.filter (fun j => 5 ≤ (S i ∩ S j).card)).card ≤ k) :
    (∑ i, ∑ j, ((q : ℝ) ^ (S i ∩ S j).card - 1)) ≤
      (Fintype.card I : ℝ) * ((c : ℝ) * (q : ℝ)^4 + (k : ℝ) * (q : ℝ)^8) := by
  classical
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  calc
    _ ≤ ∑ i : I, ∑ j : I,
        ((if (S i ∩ S j).Nonempty then (q : ℝ)^4 else 0) +
          if 5 ≤ (S i ∩ S j).card then (q : ℝ)^8 else 0) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      let t := S i ∩ S j
      change (q : ℝ)^t.card - 1 ≤
        (if t.Nonempty then (q : ℝ)^4 else 0) + (if 5 ≤ t.card then (q : ℝ)^8 else 0)
      by_cases hn : t.Nonempty
      · rw [if_pos hn]
        by_cases hh : 5 ≤ t.card
        · rw [if_pos hh]
          have h8 : t.card ≤ 8 := (Finset.card_le_card Finset.inter_subset_left).trans (hsize i)
          have hle := pow_le_pow_right₀ hq h8
          linarith [show 0 ≤ (q : ℝ)^4 by positivity]
        · rw [if_neg hh, add_zero]
          have h4 : t.card ≤ 4 := by omega
          linarith [pow_le_pow_right₀ hq h4]
      · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
    _ ≤ ∑ _ : I, ((c : ℝ) * (q : ℝ)^4 + (k : ℝ) * (q : ℝ)^8) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have lo : (((univ : Finset I).filter (fun j => (S i ∩ S j).Nonempty)).card : ℝ) ≤ c := by
        exact_mod_cast hlo i
      have hi : (((univ : Finset I).filter (fun j => 5 ≤ (S i ∩ S j).card)).card : ℝ) ≤ k := by
        exact_mod_cast hhi i
      gcongr
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The carrier indices whose entire prescribed anchor sets were selected. -/
noncomputable def successful {B I : Type*} [DecidableEq B] [Fintype I] {q : ℕ} [NeZero q]
    (S : I → Finset B) (χ : B → Fin q) : Finset I :=
  univ.filter fun i => ∀ a ∈ S i, χ a = 0

/-- Failure to find two carriers has small probability under the two overlap bounds. -/
theorem mean_failure_le {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I] {q m : ℕ} [NeZero q]
    (S : I → Finset B) (c k : ℕ) (hsize : ∀ i, (S i).card ≤ 8)
    (hlo : ∀ i, (univ.filter (fun j => (S i ∩ S j).Nonempty)).card ≤ c)
    (hhi : ∀ i, (univ.filter (fun j => 5 ≤ (S i ∩ S j).card)).card ≤ k)
    (hm : 0 < m) (hlarge : q^8 ≤ m) (hdegree : 2*m ≤ Fintype.card I) :
    (𝔼 χ : B → Fin q, if (successful S χ).card ≤ 1 then (1 : ℝ) else 0) ≤
      2 * ((c : ℝ) * (q : ℝ)^4 + (k : ℝ) * (q : ℝ)^8) / (m : ℝ) := by
  classical
  let d : ℝ := Fintype.card I
  let bound : ℝ := (c : ℝ) * (q : ℝ)^4 + (k : ℝ) * (q : ℝ)^8
  let fail (χ : B → Fin q) : ℝ := if (successful S χ).card ≤ 1 then 1 else 0
  let X (χ : B → Fin q) := ∑ i, weight (S i) χ
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : 2 * (m : ℝ) ≤ d := by
    change 2 * (m : ℝ) ≤ (Fintype.card I : ℝ)
    exact_mod_cast hdegree
  have hdpos : 0 < d := by linarith
  have hqr : (q : ℝ)^8 ≤ (m : ℝ) := by exact_mod_cast hlarge
  have hsmall (χ : B → Fin q) (hχ : (successful S χ).card ≤ 1) : X χ ≤ (q : ℝ)^8 := by
    have hcount : ((successful S χ).card : ℝ) ≤ 1 := by exact_mod_cast hχ
    calc
      X χ ≤ ∑ i ∈ successful S χ, (q : ℝ)^8 := by
        dsimp [X, successful]
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : ∀ a ∈ S i, χ a = 0
        · simp only [weight, hit, if_pos hi, mul_one]
          exact pow_le_pow_right₀ hq (hsize i)
        · simp only [weight, hit, if_neg hi, mul_zero, le_refl]
      _ = ((successful S χ).card : ℝ) * (q : ℝ)^8 := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ (q : ℝ)^8)
  have hpoint (χ : B → Fin q) : fail χ * (d / 2)^2 ≤ (X χ - d)^2 := by
    by_cases hχ : (successful S χ).card ≤ 1
    · rw [show fail χ = 1 from if_pos hχ, one_mul]
      calc
        _ ≤ (d - X χ)^2 :=
          pow_le_pow_left₀ (by positivity) (by linarith [hsmall χ hχ]) _
        _ = _ := by ring
    · simp [fail, hχ, sq_nonneg]
  have hvar : (𝔼 χ : B → Fin q, (X χ - d)^2) ≤ d * bound := by
    dsimp [X, d, bound]
    rw [mean_square_deviation]
    exact sum_covariance_le S c k hsize hlo hhi
  have hsq : (𝔼 χ : B → Fin q, fail χ) * (d / 2)^2 ≤ d * bound := by
    rw [Finset.expect_mul]
    exact (Finset.expect_le_expect (fun χ _ => hpoint χ)).trans hvar
  have hscaled : (𝔼 χ : B → Fin q, fail χ) * d ≤ 4 * bound := by
    apply le_of_mul_le_mul_right _ hdpos
    calc
      _ = 4 * ((𝔼 χ : B → Fin q, fail χ) * (d / 2)^2) := by ring
      _ ≤ 4 * (d * bound) := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = _ := by ring
  change (𝔼 χ : B → Fin q, fail χ) ≤ _
  apply (le_div_iff₀ hmR).2
  have hnonneg : 0 ≤ (𝔼 χ : B → Fin q, fail χ) :=
    Finset.expect_nonneg fun χ _ => by dsimp [fail]; split_ifs <;> norm_num
  have hmul := mul_le_mul_of_nonneg_left hd hnonneg
  linarith [hscaled]

end Erdos101TwoRound
