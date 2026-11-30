import Mathlib

/-!
Every nine points of the Euclidean plane determine an angle of at least 5π/7.
It follows that the minimax angle is exactly 5π/7 at both nine and ten points.

The definition of `minimaxAngle` is from FormalConjectures/ErdosProblems/504.lean,
FC 9097e2f90e66d2f6244209cb1c07f7120d17ec53, copyright 2026 The Formal Conjectures
Authors, Apache 2.0. The result is a special case of Bl. Sendov, Acta Math. Hungar. 69
(1995), 27–46, Theorem 4.1, DOI 10.1007/BF01874605. The upper construction and
supremum argument below are adapted from @graydeveloper01's merged Sendov R1,
Open Math Agents git blob c92ff58080b449b8e453794d233fda831432cdab.

For the lower bound, decompose each direction into one of fourteen sectors and a
real offset. Sector membership restricts the possible directions at each vertex to
28 masks. Every admissible nine-mask clique has a finite certificate forcing a
strict cycle among offsets. The geometric reduction, mask enumeration, checker soundness,
and 1,470 entries are all verified within Lean.
-/

namespace SendovResearch

open Real EuclideanGeometry

noncomputable def minimaxAngle (N : ℕ) : ℝ :=
  sSup {α : ℝ | α ∈ Set.Icc 0 π ∧
    ∀ S : Finset ℂ, S.card = N →
      ∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧
        α ≤ EuclideanGeometry.angle x z y}

end SendovResearch

namespace SendovConstructions

open Real

lemma pol_ne_zero {w : ℂ} {φ : ℝ} (h : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ (w : ℂ) = (ρ₀ : ℂ) * Complex.exp (((φ :
    ℝ) : ℂ) * Complex.I))) : w ≠ 0 := by
  obtain ⟨r, hr, rfl⟩ := h
  exact mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)

lemma pol_neg {w : ℂ} {φ : ℝ} (h : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ (w : ℂ) = (ρ₀ : ℂ) * Complex.exp (((φ : ℝ) :
    ℂ) * Complex.I))) : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ((-w) : ℂ) = (ρ₀ : ℂ) * Complex.exp ((((φ + π) : ℝ) :
    ℂ) * Complex.I)) := by
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨r, hr, ?_⟩
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

lemma pol_neg' {w : ℂ} {φ : ℝ} (h : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ (w : ℂ) = (ρ₀ : ℂ) * Complex.exp (((φ : ℝ)
    : ℂ) * Complex.I))) : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ((-w) : ℂ) = (ρ₀ : ℂ) * Complex.exp ((((φ - π) : ℝ) :
    ℂ) * Complex.I)) := by
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨r, hr, ?_⟩
  push_cast
  rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
  field_simp

lemma pol_norm_eq {w : ℂ} {φ : ℝ} {r : ℝ} (hr : 0 < r)
    (h : w = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) : ‖w‖ = r := by
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.le]

lemma pol_arg {w : ℂ} (hw : w ≠ 0) : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ (w : ℂ) = (ρ₀ : ℂ) * Complex.exp
    ((((Complex.arg w) : ℝ) : ℂ) * Complex.I)) :=
  ⟨‖w‖, norm_pos_iff.mpr hw, (Complex.norm_mul_exp_arg_mul_I w).symm⟩

lemma angle_pol {p q r : ℂ} {φ ψ : ℝ} (h1 : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ((p - q) : ℂ) = (ρ₀ : ℂ) *
    Complex.exp (((φ : ℝ) : ℂ) * Complex.I))) (h2 : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ((r - q) : ℂ) = (ρ₀ : ℂ) *
    Complex.exp (((ψ : ℝ) : ℂ) * Complex.I)))
    (h : |φ - ψ| ≤ π) : EuclideanGeometry.angle p q r = |φ - ψ| := by
  obtain ⟨s, hs, e1⟩ := h1
  obtain ⟨t, ht, e2⟩ := h2
  unfold EuclideanGeometry.angle
  simp only [vsub_eq_sub]
  rw [e1, e2]
  have c1 : ((s : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
      = s • Complex.exp ((φ : ℂ) * Complex.I) := by simp
  have c2 : ((t : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))
      = t • Complex.exp ((ψ : ℂ) * Complex.I) := by simp
  rw [c1, c2, InnerProductGeometry.angle_smul_left_of_pos _ _ hs,
    InnerProductGeometry.angle_smul_right_of_pos _ _ ht]
  unfold InnerProductGeometry.angle
  have hin : inner ℝ (Complex.exp ((φ : ℂ) * Complex.I)) (Complex.exp ((ψ : ℂ) * Complex.I))
      = Real.cos (|φ - ψ|) := by
    rw [Real.cos_abs, Real.cos_sub, Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  rw [hin, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
  simp only [mul_one, div_one]
  exact Real.arccos_cos (abs_nonneg _) h

lemma pol_add_two_pi {w : ℂ} {φ : ℝ} (h : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ (w : ℂ) = (ρ₀ : ℂ) * Complex.exp (((φ
    : ℝ) : ℂ) * Complex.I))) : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ (w : ℂ) = (ρ₀ : ℂ) * Complex.exp ((((φ + 2 * π)
    : ℝ) : ℂ) * Complex.I)) := by
  have := pol_neg (pol_neg h)
  rw [neg_neg] at this
  have e : φ + π + π = φ + 2 * π := by ring
  rwa [e] at this

lemma pol_sub_two_pi {w : ℂ} {φ : ℝ} (h : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ (w : ℂ) = (ρ₀ : ℂ) * Complex.exp (((φ
    : ℝ) : ℂ) * Complex.I))) : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ (w : ℂ) = (ρ₀ : ℂ) * Complex.exp ((((φ - 2 * π)
    : ℝ) : ℂ) * Complex.I)) := by
  have := pol_neg' (pol_neg' h)
  rw [neg_neg] at this
  have e : φ - π - π = φ - 2 * π := by ring
  rwa [e] at this

lemma pol_mul {w w' : ℂ} {φ φ' : ℝ} (h : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ (w : ℂ) = (ρ₀ : ℂ) * Complex.exp (((φ
    : ℝ) : ℂ) * Complex.I))) (h' : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ (w' : ℂ) = (ρ₀ : ℂ) * Complex.exp (((φ' : ℝ)
    : ℂ) * Complex.I))) : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ((w * w') : ℂ) = (ρ₀ : ℂ) * Complex.exp ((((φ + φ') :
    ℝ) : ℂ) * Complex.I)) := by
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨s, hs, rfl⟩ := h'
  refine ⟨r * s, mul_pos hr hs, ?_⟩
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

lemma angle_le {p q r : ℂ} {φ φ' B : ℝ} (h1 : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ((p - q) : ℂ) = (ρ₀ : ℂ) *
    Complex.exp (((φ : ℝ) : ℂ) * Complex.I))) (h2 : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ((r - q) : ℂ) = (ρ₀ : ℂ) *
    Complex.exp (((φ' : ℝ) : ℂ) * Complex.I)))
    (hB : B ≤ π)
    (h : |φ - φ'| ≤ B ∨ |φ - φ' + 2 * π| ≤ B ∨ |φ - φ' - 2 * π| ≤ B) :
    EuclideanGeometry.angle p q r ≤ B := by
  rcases h with h | h | h
  · rw [angle_pol h1 h2 (by linarith)]; exact h
  · have e : φ + 2 * π - φ' = φ - φ' + 2 * π := by ring
    rw [angle_pol (pol_add_two_pi h1) h2 (by rw [e]; linarith), e]; exact h
  · have e : φ - 2 * π - φ' = φ - φ' - 2 * π := by ring
    rw [angle_pol (pol_sub_two_pi h1) h2 (by rw [e]; linarith), e]; exact h

lemma pol_one_add {η : ℝ} (hη : 0 < η) (hη2 : η ≤ π / 2) {u : ℂ}
    (hu : 2 * ‖u‖ ≤ Real.sin η) : ∃ ψ : ℝ, |ψ| ≤ η ∧ (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ((1 + u) : ℂ) = (ρ₀ : ℂ) *
        Complex.exp (((ψ : ℝ) : ℂ) * Complex.I)) := by
  have hs1 : Real.sin η ≤ 1 := Real.sin_le_one η
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
  have hre : (1 : ℝ) / 2 ≤ (1 + u).re := by
    have := Complex.abs_re_le_norm u
    have := (abs_le.mp this).1
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hne : (1 + u) ≠ 0 := by
    intro h
    rw [h] at hre
    simp at hre
    linarith
  have hnorm : (1 : ℝ) / 2 ≤ ‖1 + u‖ := le_trans hre (Complex.re_le_norm _)
  have hnpos : 0 < ‖1 + u‖ := by linarith
  have him : |(1 + u).im| ≤ ‖u‖ := by
    simpa using Complex.abs_im_le_norm u
  have ht : |(1 + u).im / ‖1 + u‖| ≤ Real.sin η := by
    rw [abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos]
    nlinarith
  refine ⟨Complex.arg (1 + u), ?_, pol_arg hne⟩
  rw [Complex.arg_of_re_nonneg (by linarith)]
  obtain ⟨t1, t2⟩ := abs_le.mp ht
  rw [abs_le]
  constructor
  · have := Real.arcsin_le_arcsin (x := Real.sin (-η)) (y := (1 + u).im / ‖1 + u‖)
      (by rw [Real.sin_neg]; exact t1)
    rwa [Real.arcsin_sin (by linarith) (by linarith)] at this
  · have := Real.arcsin_le_arcsin t2
    rwa [Real.arcsin_sin (by linarith) (by linarith)] at this

lemma pol_pow {z : ℂ} {ρ θ : ℝ} (hρ : 0 < ρ)
    (hz : z = (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (k : ℕ) :
    (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ((z ^ k) : ℂ) = (ρ₀ : ℂ) * Complex.exp ((((k * θ) : ℝ) : ℂ) * Complex.I))
        := by
  refine ⟨ρ ^ k, pow_pos hρ k, ?_⟩
  rw [hz, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

lemma pt_diff {z : ℂ} {n : ℕ} (hz : ‖z‖ ≤ 1) {T T' : Finset ℕ}
    (hT : T ⊆ Finset.range n) (hT' : T' ⊆ Finset.range n) (hne : T ≠ T') :
    ∃ k, k < n ∧ (k ∈ T ↔ k ∉ T') ∧ ∃ u : ℂ, ‖u‖ ≤ n * ‖z‖ ∧
      (k ∈ T → (∑ k ∈ Finset.range n, if k ∈ T then z ^ k else 0) - (∑ k ∈ Finset.range n, if k ∈
          T' then z ^ k else 0) = z ^ k * (1 + u)) ∧
      (k ∉ T → (∑ k ∈ Finset.range n, if k ∈ T then z ^ k else 0) - (∑ k ∈ Finset.range n, if k ∈
          T' then z ^ k else 0) = -(z ^ k * (1 + u))) := by
  classical
  have hD : ((Finset.range n).filter (fun k => ¬ (k ∈ T ↔ k ∈ T'))).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext k
    by_cases hk : k ∈ Finset.range n
    · have : k ∉ (Finset.range n).filter (fun k => ¬ (k ∈ T ↔ k ∈ T')) := by
        rw [hemp]; exact Finset.notMem_empty _
      rw [Finset.mem_filter] at this
      tauto
    · exact ⟨fun h => absurd (hT h) hk, fun h => absurd (hT' h) hk⟩
  set k0 := ((Finset.range n).filter (fun k => ¬ (k ∈ T ↔ k ∈ T'))).min' hD with hk0
  have hk0mem := Finset.min'_mem _ hD
  rw [← hk0, Finset.mem_filter, Finset.mem_range] at hk0mem
  obtain ⟨hk0n, hk0d⟩ := hk0mem
  have hbelow : ∀ k, k < k0 → (k ∈ T ↔ k ∈ T') := by
    intro k hk
    by_contra hc
    have hmem : k ∈ (Finset.range n).filter (fun k => ¬ (k ∈ T ↔ k ∈ T')) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩
    have := Finset.min'_le _ k hmem
    omega
  set e : ℕ → ℂ := fun k => (if k ∈ T then (1 : ℂ) else 0) - (if k ∈ T' then 1 else 0) with he
  set w : ℂ := ∑ k ∈ Finset.range n, if k0 < k then e k * z ^ (k - k0) else 0 with hw
  have hsum : (∑ k ∈ Finset.range n, if k ∈ T then z ^ k else 0) - (∑ k ∈ Finset.range n, if k ∈ T'
      then z ^ k else 0) = z ^ k0 * (e k0 + w) := by
    rw [← Finset.sum_sub_distrib, mul_add, hw, Finset.mul_sum]
    have h1 : z ^ k0 * e k0 = ∑ k ∈ Finset.range n, if k = k0 then z ^ k0 * e k0 else 0 := by
      rw [Finset.sum_ite_eq' (Finset.range n) k0]
      simp [hk0n]
    rw [h1, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rcases lt_trichotomy k k0 with hlt | heq | hgt
    · have := hbelow k hlt
      have hk1 : ¬ k = k0 := by omega
      have hk2 : ¬ k0 < k := by omega
      rw [if_neg hk1, if_neg hk2]
      by_cases hkT : k ∈ T
      · have hkT' : k ∈ T' := this.mp hkT
        simp [hkT, hkT']
      · have hkT' : k ∉ T' := fun h => hkT (this.mpr h)
        simp [hkT, hkT']
    · have hk2 : ¬ k0 < k := by omega
      rw [if_pos heq, if_neg hk2, heq]
      simp only [he]
      split_ifs <;> ring
    · have hk1 : ¬ k = k0 := by omega
      rw [if_neg hk1, if_pos hgt]
      have hpow : z ^ k = z ^ k0 * z ^ (k - k0) := by
        rw [← pow_add]; congr 1; omega
      simp only [he, hpow]
      split_ifs <;> ring
  have hebound : ∀ k, ‖e k‖ ≤ 1 := by
    intro k
    simp only [he]
    split_ifs <;> simp
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hwb : ‖w‖ ≤ n * ‖z‖ := by
    have := norm_sum_le_of_le (Finset.range n)
      (f := fun k => if k0 < k then e k * z ^ (k - k0) else 0) (n := fun _ => ‖z‖) (by
        intro k _
        by_cases hk : k0 < k
        · rw [if_pos hk, norm_mul, norm_pow]
          have h1 : ‖z‖ ^ (k - k0) ≤ ‖z‖ := pow_le_of_le_one hz0 hz (by omega)
          have h2 := hebound k
          have h3 : 0 ≤ ‖z‖ ^ (k - k0) := pow_nonneg hz0 _
          nlinarith [norm_nonneg (e k)]
        · rw [if_neg hk, norm_zero]; exact hz0)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    exact this
  refine ⟨k0, hk0n, by tauto, ?_⟩
  by_cases hkT : k0 ∈ T
  · have hkT' : k0 ∉ T' := by tauto
    refine ⟨w, hwb, fun _ => ?_, fun h => absurd hkT h⟩
    rw [hsum]
    simp [he, hkT, hkT']
  · have hkT' : k0 ∈ T' := by tauto
    refine ⟨-w, by rw [norm_neg]; exact hwb, fun h => absurd h hkT, fun _ => ?_⟩
    rw [hsum]
    simp [he, hkT, hkT']
    ring

lemma good_symm {η ν1 ν2 : ℝ} (h : (|(ν1 : ℝ) - (ν2 : ℝ)| ≤ π - 2 * η ∨ |(ν1 : ℝ) - (ν2 : ℝ) + 2 *
    π| ≤ π - 2 * η ∨ |(ν1 : ℝ) - (ν2 : ℝ) - 2 * π| ≤ π - 2 * η)) : (|(ν2 : ℝ) - (ν1 : ℝ)| ≤ π - 2 *
    η ∨ |(ν2 : ℝ) - (ν1 : ℝ) + 2 * π| ≤ π - 2 * η ∨ |(ν2 : ℝ) - (ν1 : ℝ) - 2 * π| ≤ π - 2 * η) := by
  rcases h with h | h | h
  · left; rw [abs_sub_comm]; exact h
  · right; right
    have e : ν2 - ν1 - 2 * π = -(ν1 - ν2 + 2 * π) := by ring
    rw [e, abs_neg]; exact h
  · right; left
    have e : ν2 - ν1 + 2 * π = -(ν1 - ν2 - 2 * π) := by ring
    rw [e, abs_neg]; exact h

lemma kfacts {η j : ℝ} {n k : ℕ} (hη : 0 < η) (hk : (k : ℝ) + j ≤ n) :
    0 ≤ (k : ℝ) * η ∧ (k : ℝ) * η + j * η ≤ n * η := by
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · positivity
  · nlinarith

lemma good_intra {η β : ℝ} {n : ℕ} (hη : 0 < η) (hM : 2 * (n : ℝ) * η - η = π)
    {T : Finset ℕ} {k k' : ℕ} (hk : k + 3 ≤ n) (hk' : k' + 3 ≤ n) :
    (|((β + k * (2 * η) + (if k ∈ T then π else 0)) : ℝ) - ((β + k' * (2 * η) + (if k' ∈ T then π
        else 0)) : ℝ)| ≤ π - 2 * η ∨ |((β + k * (2 * η) + (if k ∈ T then π else 0)) : ℝ) - ((β + k'
        * (2 * η) + (if k' ∈ T then π else 0)) : ℝ) + 2 * π| ≤ π - 2 * η ∨ |((β + k * (2 * η) + (if
        k ∈ T then π else 0)) : ℝ) - ((β + k' * (2 * η) + (if k' ∈ T then π else 0)) : ℝ) - 2 * π|
        ≤ π - 2 * η) := by
  have c2 : (k : ℝ) + 3 ≤ n := by exact_mod_cast hk
  have c2' : (k' : ℝ) + 3 ≤ n := by exact_mod_cast hk'
  obtain ⟨a1, a2⟩ := kfacts hη c2
  obtain ⟨b1, b2⟩ := kfacts hη c2'
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · have c1 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hlt
    have d1 : (k : ℝ) * η + η ≤ k' * η := by nlinarith
    split_ifs <;>
    first
      | (left; rw [abs_le]; constructor <;> linarith)
      | (right; left; rw [abs_le]; constructor <;> linarith)
  · subst heq
    left
    rw [sub_self, abs_zero]
    linarith
  · have c1 : (k' : ℝ) + 1 ≤ k := by exact_mod_cast hgt
    have d1 : (k' : ℝ) * η + η ≤ k * η := by nlinarith
    split_ifs <;>
    first
      | (left; rw [abs_le]; constructor <;> linarith)
      | (right; left; rw [abs_le]; constructor <;> linarith)
      | (right; right; rw [abs_le]; constructor <;> linarith)

lemma good_mix {η : ℝ} {n : ℕ} (hη : 0 < η) (hM : 2 * (n : ℝ) * η - η = π)
    {T : Finset ℕ} {k : ℕ} {ν : ℝ} :
    (k + 3 ≤ n → (ν = 0 ∨ ν = η) →
      (|(ν : ℝ) - ((3 * η + k * (2 * η) + (if k ∈ T then π else 0)) : ℝ)| ≤ π - 2 * η ∨ |(ν : ℝ) -
          ((3 * η + k * (2 * η) + (if k ∈ T then π else 0)) : ℝ) + 2 * π| ≤ π - 2 * η ∨ |(ν : ℝ) -
          ((3 * η + k * (2 * η) + (if k ∈ T then π else 0)) : ℝ) - 2 * π| ≤ π - 2 * η)) ∧
    (k + 3 ≤ n → (ν = π ∨ ν = π - η) →
      (|(ν : ℝ) - ((2 * η + k * (2 * η) + (if k ∈ T then π else 0)) : ℝ)| ≤ π - 2 * η ∨ |(ν : ℝ) -
          ((2 * η + k * (2 * η) + (if k ∈ T then π else 0)) : ℝ) + 2 * π| ≤ π - 2 * η ∨ |(ν : ℝ) -
          ((2 * η + k * (2 * η) + (if k ∈ T then π else 0)) : ℝ) - 2 * π| ≤ π - 2 * η)) ∧
    (k + 4 ≤ n → (ν = η + π ∨ ν = -η) →
      (|(ν : ℝ) - ((3 * η + k * (2 * η) + (if k ∈ T then π else 0)) : ℝ)| ≤ π - 2 * η ∨ |(ν : ℝ) -
          ((3 * η + k * (2 * η) + (if k ∈ T then π else 0)) : ℝ) + 2 * π| ≤ π - 2 * η ∨ |(ν : ℝ) -
          ((3 * η + k * (2 * η) + (if k ∈ T then π else 0)) : ℝ) - 2 * π| ≤ π - 2 * η)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hk hν
    have c2 : (k : ℝ) + 3 ≤ n := by exact_mod_cast hk
    obtain ⟨a1, a2⟩ := kfacts hη c2
    rcases hν with rfl | rfl <;> split_ifs <;>
    first
      | (left; rw [abs_le]; constructor <;> linarith)
      | (right; left; rw [abs_le]; constructor <;> linarith)
  · intro hk hν
    have c2 : (k : ℝ) + 3 ≤ n := by exact_mod_cast hk
    obtain ⟨a1, a2⟩ := kfacts hη c2
    rcases hν with rfl | rfl <;> split_ifs <;>
    first
      | (left; rw [abs_le]; constructor <;> linarith)
  · intro hk hν
    have c2 : (k : ℝ) + 4 ≤ n := by exact_mod_cast hk
    obtain ⟨a1, a2⟩ := kfacts hη c2
    rcases hν with rfl | rfl <;> split_ifs <;>
    first
      | (left; rw [abs_le]; constructor <;> linarith)
      | (right; left; rw [abs_le]; constructor <;> linarith)

lemma good_inter {η : ℝ} {n : ℕ} (hη : 0 < η) (hn : 3 ≤ n) (hM : 2 * (n : ℝ) * η - η = π)
    {ν1 ν2 : ℝ} :
    ((ν1 = 0 ∨ ν1 = η) → (ν2 = 0 ∨ ν2 = η) → (|(ν1 : ℝ) - (ν2 : ℝ)| ≤ π - 2 * η ∨ |(ν1 : ℝ) - (ν2 :
        ℝ) + 2 * π| ≤ π - 2 * η ∨ |(ν1 : ℝ) - (ν2 : ℝ) - 2 * π| ≤ π - 2 * η)) ∧
    ((ν1 = π ∨ ν1 = π - η) → (ν2 = π ∨ ν2 = π - η) → (|(ν1 : ℝ) - (ν2 : ℝ)| ≤ π - 2 * η ∨ |(ν1 : ℝ)
        - (ν2 : ℝ) + 2 * π| ≤ π - 2 * η ∨ |(ν1 : ℝ) - (ν2 : ℝ) - 2 * π| ≤ π - 2 * η)) ∧
    ((ν1 = η + π ∨ ν1 = -η) → (ν2 = η + π ∨ ν2 = -η) → (|(ν1 : ℝ) - (ν2 : ℝ)| ≤ π - 2 * η ∨ |(ν1 :
        ℝ) - (ν2 : ℝ) + 2 * π| ≤ π - 2 * η ∨ |(ν1 : ℝ) - (ν2 : ℝ) - 2 * π| ≤ π - 2 * η)) := by
  have c : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have d : 3 * η ≤ n * η := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;>
  · intro h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    first
      | (left; rw [abs_le]; constructor <;> linarith)
      | (right; left; rw [abs_le]; constructor <;> linarith)
      | (right; right; rw [abs_le]; constructor <;> linarith)

lemma good {η : ℝ} {n : ℕ} (hη : 0 < η) (hn : 3 ≤ n) (hM : 2 * (n : ℝ) * η - η = π)
    {c : ℕ} {T : Finset ℕ} {ν1 ν2 : ℝ} (h1 : (((c : ℕ) = 0 ∧ ((ν1 : ℝ) = 0 ∨ (ν1 : ℝ) = η ∨ ∃ κ₀ :
        ℕ, κ₀ + 3 ≤ n ∧ (ν1 : ℝ) = 3 * η + κ₀ * (2 * η) + (if κ₀ ∈ T then π else 0))) ∨ ((c : ℕ) =
        1 ∧ ((ν1 : ℝ) = π ∨ (ν1 : ℝ) = π - η ∨ ∃ κ₀ : ℕ, κ₀ + 3 ≤ n ∧ (ν1 : ℝ) = 2 * η + κ₀ * (2 *
        η) + (if κ₀ ∈ T then π else 0))) ∨ ((c : ℕ) = 2 ∧ ((ν1 : ℝ) = η + π ∨ (ν1 : ℝ) = -η ∨ ∃ κ₀
        : ℕ, κ₀ + 4 ≤ n ∧ (ν1 : ℝ) = 3 * η + κ₀ * (2 * η) + (if κ₀ ∈ T then π else 0))))) (h2 :
        (((c : ℕ) = 0 ∧ ((ν2 : ℝ) = 0 ∨ (ν2 : ℝ) = η ∨ ∃ κ₀ : ℕ, κ₀ + 3 ≤ n ∧ (ν2 : ℝ) = 3 * η + κ₀
        * (2 * η) + (if κ₀ ∈ T then π else 0))) ∨ ((c : ℕ) = 1 ∧ ((ν2 : ℝ) = π ∨ (ν2 : ℝ) = π - η ∨
        ∃ κ₀ : ℕ, κ₀ + 3 ≤ n ∧ (ν2 : ℝ) = 2 * η + κ₀ * (2 * η) + (if κ₀ ∈ T then π else 0))) ∨ ((c
        : ℕ) = 2 ∧ ((ν2 : ℝ) = η + π ∨ (ν2 : ℝ) = -η ∨ ∃ κ₀ : ℕ, κ₀ + 4 ≤ n ∧ (ν2 : ℝ) = 3 * η + κ₀
        * (2 * η) + (if κ₀ ∈ T then π else 0))))) :
    (|(ν1 : ℝ) - (ν2 : ℝ)| ≤ π - 2 * η ∨ |(ν1 : ℝ) - (ν2 : ℝ) + 2 * π| ≤ π - 2 * η ∨ |(ν1 : ℝ) -
        (ν2 : ℝ) - 2 * π| ≤ π - 2 * η) := by
  rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · rcases h2 with ⟨-, h2⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
    · rcases h1 with a | a | ⟨k, hk, rfl⟩
      · rcases h2 with b | b | ⟨k', hk', rfl⟩
        · exact (good_inter hη hn hM).1 (Or.inl a) (Or.inl b)
        · exact (good_inter hη hn hM).1 (Or.inl a) (Or.inr b)
        · exact (good_mix hη hM).1 hk' (Or.inl a)
      · rcases h2 with b | b | ⟨k', hk', rfl⟩
        · exact (good_inter hη hn hM).1 (Or.inr a) (Or.inl b)
        · exact (good_inter hη hn hM).1 (Or.inr a) (Or.inr b)
        · exact (good_mix hη hM).1 hk' (Or.inr a)
      · rcases h2 with b | b | ⟨k', hk', rfl⟩
        · exact good_symm ((good_mix hη hM).1 hk (Or.inl b))
        · exact good_symm ((good_mix hη hM).1 hk (Or.inr b))
        · exact good_intra hη hM hk hk'
    · omega
    · omega
  · rcases h2 with ⟨hc, -⟩ | ⟨-, h2⟩ | ⟨hc, -⟩
    · omega
    · rcases h1 with a | a | ⟨k, hk, rfl⟩
      · rcases h2 with b | b | ⟨k', hk', rfl⟩
        · exact (good_inter hη hn hM).2.1 (Or.inl a) (Or.inl b)
        · exact (good_inter hη hn hM).2.1 (Or.inl a) (Or.inr b)
        · exact (good_mix hη hM).2.1 hk' (Or.inl a)
      · rcases h2 with b | b | ⟨k', hk', rfl⟩
        · exact (good_inter hη hn hM).2.1 (Or.inr a) (Or.inl b)
        · exact (good_inter hη hn hM).2.1 (Or.inr a) (Or.inr b)
        · exact (good_mix hη hM).2.1 hk' (Or.inr a)
      · rcases h2 with b | b | ⟨k', hk', rfl⟩
        · exact good_symm ((good_mix hη hM).2.1 hk (Or.inl b))
        · exact good_symm ((good_mix hη hM).2.1 hk (Or.inr b))
        · exact good_intra hη hM hk hk'
    · omega
  · rcases h2 with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨-, h2⟩
    · omega
    · omega
    · rcases h1 with a | a | ⟨k, hk, rfl⟩
      · rcases h2 with b | b | ⟨k', hk', rfl⟩
        · exact (good_inter hη hn hM).2.2 (Or.inl a) (Or.inl b)
        · exact (good_inter hη hn hM).2.2 (Or.inl a) (Or.inr b)
        · exact (good_mix hη hM).2.2 hk' (Or.inl a)
      · rcases h2 with b | b | ⟨k', hk', rfl⟩
        · exact (good_inter hη hn hM).2.2 (Or.inr a) (Or.inl b)
        · exact (good_inter hη hn hM).2.2 (Or.inr a) (Or.inr b)
        · exact (good_mix hη hM).2.2 hk' (Or.inr a)
      · rcases h2 with b | b | ⟨k', hk', rfl⟩
        · exact good_symm ((good_mix hη hM).2.2 hk (Or.inl b))
        · exact good_symm ((good_mix hη hM).2.2 hk (Or.inr b))
        · exact good_intra hη hM (by omega) (by omega)

lemma pt_norm {z : ℂ} (hz : ‖z‖ ≤ 1) (m : ℕ) (T : Finset ℕ) : ‖(∑ k ∈ Finset.range m, if k ∈ T then
    z ^ k else 0)‖ ≤ m := by
  have := norm_sum_le_of_le (Finset.range m) (f := fun k => if k ∈ T then z ^ k else 0)
    (n := fun _ => (1 : ℝ)) (by
      intro k _
      split_ifs
      · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz
      · rw [norm_zero]; exact zero_le_one)
  simpa using this

lemma pol_far {η' d : ℝ} (hη : 0 < η') (hη2 : η' ≤ π / 2) {D w : ℂ} (hD : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ (D :
    ℂ) = (ρ₀ : ℂ) * Complex.exp (((d : ℝ) : ℂ) * Complex.I)))
    (hDn : 1 / 2 ≤ ‖D‖) (hw : 4 * ‖w‖ ≤ Real.sin η') :
    ∃ ψ : ℝ, |ψ| ≤ η' ∧ (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ((D + w) : ℂ) = (ρ₀ : ℂ) * Complex.exp ((((d + ψ) : ℝ)
        : ℂ) * Complex.I)) := by
  have hD0 := pol_ne_zero hD
  have hpos : 0 < ‖D‖ := by linarith
  have hw0 := norm_nonneg w
  obtain ⟨ψ, hψ, hp⟩ := pol_one_add hη hη2 (u := w / D) (by
    rw [norm_div, ← mul_div_assoc, div_le_iff₀ hpos]
    nlinarith)
  refine ⟨ψ, hψ, ?_⟩
  have := pol_mul hD hp
  have e : D * (1 + w / D) = D + w := by field_simp
  rwa [e] at this

lemma ctr_dir {η : ℝ} (hη : 0 < η) (hη2 : η < π / 2) {c c' : ℕ} (hc : c ≤ 2) (hc' : c' ≤ 2)
    (hne : c ≠ c') :
    ∃ d : ℝ, (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ (((if (c' : ℕ) = 0 then (0 : ℂ) else if (c' : ℕ) = 1 then (1 : ℂ)
        else ((1 / (2 * Real.cos η) : ℝ) : ℂ) * Complex.exp ((η : ℂ) * Complex.I)) - (if (c : ℕ) =
        0 then (0 : ℂ) else if (c : ℕ) = 1 then (1 : ℂ) else ((1 / (2 * Real.cos η) : ℝ) : ℂ) *
        Complex.exp ((η : ℂ) * Complex.I))) : ℂ) = (ρ₀ : ℂ) * Complex.exp (((d : ℝ) : ℂ) *
        Complex.I)) ∧ 1 / 2 ≤ ‖(if (c' : ℕ) = 0 then (0 : ℂ) else if (c' : ℕ) = 1 then (1 : ℂ) else
        ((1 / (2 * Real.cos η) : ℝ) : ℂ) * Complex.exp ((η : ℂ) * Complex.I)) - (if (c : ℕ) = 0
        then (0 : ℂ) else if (c : ℕ) = 1 then (1 : ℂ) else ((1 / (2 * Real.cos η) : ℝ) : ℂ) *
        Complex.exp ((η : ℂ) * Complex.I))‖ ∧
      ((c = 0 ∧ (d = 0 ∨ d = η)) ∨ (c = 1 ∧ (d = π ∨ d = π - η)) ∨
        (c = 2 ∧ (d = η + π ∨ d = -η))) := by
  have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith, hη2⟩
  have hcos1 : Real.cos η ≤ 1 := Real.cos_le_one η
  set r : ℝ := 1 / (2 * Real.cos η) with hr
  have hr0 : 0 < r := by positivity
  have hr2 : 1 / 2 ≤ r := by
    rw [hr, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hrc : r * Real.cos η = 1 / 2 := by rw [hr]; field_simp
  have p01 : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ((1 : ℂ) : ℂ) = (ρ₀ : ℂ) * Complex.exp (((0 : ℝ) : ℂ) *
      Complex.I)) := ⟨1, one_pos, by simp⟩
  have p02 : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ (((r : ℂ) * Complex.exp ((η : ℂ) * Complex.I)) : ℂ) = (ρ₀ : ℂ) *
      Complex.exp (((η : ℝ) : ℂ) * Complex.I)) := ⟨r, hr0, rfl⟩
  have p12 : (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ (((r : ℂ) * Complex.exp ((η : ℂ) * Complex.I) - 1) : ℂ) = (ρ₀ : ℂ)
      * Complex.exp ((((π - η) : ℝ) : ℂ) * Complex.I)) := by
    refine ⟨r, hr0, ?_⟩
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re,
        Real.cos_pi_sub]
      linarith
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_im,
        Real.sin_pi_sub]
      ring
  have n01 : ‖(1 : ℂ)‖ = 1 := norm_one
  have n02 : ‖(r : ℂ) * Complex.exp ((η : ℂ) * Complex.I)‖ = r := pol_norm_eq hr0 rfl
  have n12 : ‖(r : ℂ) * Complex.exp ((η : ℂ) * Complex.I) - 1‖ = r := by
    obtain ⟨s, hs, e⟩ := p12
    have h1 := pol_norm_eq hs e
    have h2 : s = r := by
      have := congrArg Complex.im e
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_im,
        Real.sin_pi_sub] at this
      have hs : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη (by linarith)
      nlinarith
    rw [h1, h2]
  have e0 : (if (0 : ℕ) = 0 then (0 : ℂ) else if (0 : ℕ) = 1 then (1 : ℂ) else ((1 / (2 * Real.cos
      η) : ℝ) : ℂ) * Complex.exp ((η : ℂ) * Complex.I)) = 0 := by simp
  have e1 : (if (1 : ℕ) = 0 then (0 : ℂ) else if (1 : ℕ) = 1 then (1 : ℂ) else ((1 / (2 * Real.cos
      η) : ℝ) : ℂ) * Complex.exp ((η : ℂ) * Complex.I)) = 1 := by simp
  have e2 : (if (2 : ℕ) = 0 then (0 : ℂ) else if (2 : ℕ) = 1 then (1 : ℂ) else ((1 / (2 * Real.cos
      η) : ℝ) : ℂ) * Complex.exp ((η : ℂ) * Complex.I)) = (r : ℂ) * Complex.exp ((η : ℂ) *
      Complex.I) := by
    rw [if_neg (by norm_num), if_neg (by norm_num)]
  have s20 : (0 : ℂ) - (r : ℂ) * Complex.exp ((η : ℂ) * Complex.I)
      = -((r : ℂ) * Complex.exp ((η : ℂ) * Complex.I)) := by ring
  have s21 : (1 : ℂ) - (r : ℂ) * Complex.exp ((η : ℂ) * Complex.I)
      = -((r : ℂ) * Complex.exp ((η : ℂ) * Complex.I) - 1) := by ring
  have s10 : (0 : ℂ) - 1 = -1 := by ring
  interval_cases c <;> interval_cases c'
  · exact absurd rfl hne
  · refine ⟨0, ?_, ?_, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · rw [e1, e0, sub_zero]; exact p01
    · rw [e1, e0, sub_zero, n01]; norm_num
  · refine ⟨η, ?_, ?_, Or.inl ⟨rfl, Or.inr rfl⟩⟩
    · rw [e2, e0, sub_zero]; exact p02
    · rw [e2, e0, sub_zero, n02]; exact hr2
  · refine ⟨π, ?_, ?_, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩
    · have := pol_neg p01
      rw [zero_add] at this
      rw [e1, e0, s10]; exact this
    · rw [e1, e0, s10, norm_neg, n01]; norm_num
  · exact absurd rfl hne
  · refine ⟨π - η, ?_, ?_, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
    · rw [e2, e1]; exact p12
    · rw [e2, e1, n12]; exact hr2
  · refine ⟨η + π, ?_, ?_, Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
    · rw [e2, e0, s20]; exact pol_neg p02
    · rw [e2, e0, s20, norm_neg, n02]; exact hr2
  · refine ⟨-η, ?_, ?_, Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩
    · rw [e2, e1, s21]
      have h := pol_neg' p12
      have e : π - η - π = -η := by ring
      rwa [e] at h
    · rw [e2, e1, s21, norm_neg, n12]; exact hr2
  · exact absurd rfl hne

lemma ray {n : ℕ} {η η' ρ δ : ℝ} (hη : 0 < η) (hη2 : η < π / 2)
    (hη' : 0 < η') (hη'2 : η' ≤ π / 2) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρ2 : 2 * (n * ρ) ≤ Real.sin η') (hδ : 0 < δ) (hδ2 : 8 * (n * δ) ≤ Real.sin η')
    {z : ℂ} (hz : z = (ρ : ℂ) * Complex.exp (((2 * η : ℝ) : ℂ) * Complex.I))
    {c c' : ℕ} {T T' : Finset ℕ} (hc : c ≤ 2) (hc' : c' ≤ 2)
    (hT : T ⊆ Finset.range (if c = 2 then n - 3 else n - 2))
    (hT' : T' ⊆ Finset.range (if c' = 2 then n - 3 else n - 2))
    (hne : (c, T) ≠ (c', T')) :
    ∃ ν ψ : ℝ, |ψ| ≤ η' ∧
      (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ((((if (c' : ℕ) = 0 then (0 : ℂ) else if (c' : ℕ) = 1 then (1 : ℂ) else
          ((1 / (2 * Real.cos η) : ℝ) : ℂ) * Complex.exp ((η : ℂ) * Complex.I)) + ((δ : ℂ) *
          Complex.exp ((((if (c' : ℕ) = 1 then 2 * η else 3 * η) : ℝ) : ℂ) * Complex.I)) * (∑ k ∈
          Finset.range (n - 2), if k ∈ T' then z ^ k else 0)) - ((if (c : ℕ) = 0 then (0 : ℂ) else
          if (c : ℕ) = 1 then (1 : ℂ) else ((1 / (2 * Real.cos η) : ℝ) : ℂ) * Complex.exp ((η : ℂ)
          * Complex.I)) + ((δ : ℂ) * Complex.exp ((((if (c : ℕ) = 1 then 2 * η else 3 * η) : ℝ) :
          ℂ) * Complex.I)) * (∑ k ∈ Finset.range (n - 2), if k ∈ T then z ^ k else 0))) : ℂ) = (ρ₀
          : ℂ) * Complex.exp ((((ν + ψ) : ℝ) : ℂ) * Complex.I)) ∧ (((c : ℕ) = 0 ∧ ((ν : ℝ) = 0 ∨ (ν
          : ℝ) = η ∨ ∃ κ₀ : ℕ, κ₀ + 3 ≤ n ∧ (ν : ℝ) = 3 * η + κ₀ * (2 * η) + (if κ₀ ∈ T then π else
          0))) ∨ ((c : ℕ) = 1 ∧ ((ν : ℝ) = π ∨ (ν : ℝ) = π - η ∨ ∃ κ₀ : ℕ, κ₀ + 3 ≤ n ∧ (ν : ℝ) = 2
          * η + κ₀ * (2 * η) + (if κ₀ ∈ T then π else 0))) ∨ ((c : ℕ) = 2 ∧ ((ν : ℝ) = η + π ∨ (ν :
          ℝ) = -η ∨ ∃ κ₀ : ℕ, κ₀ + 4 ≤ n ∧ (ν : ℝ) = 3 * η + κ₀ * (2 * η) + (if κ₀ ∈ T then π else
          0)))) := by
  have hπ := Real.pi_pos
  have hzn : ‖z‖ = ρ := pol_norm_eq hρ hz
  have hz1 : ‖z‖ ≤ 1 := by rw [hzn]; exact hρ1
  have hnn : ((n - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
  have hE : ∀ c : ℕ, (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ (((δ : ℂ) * Complex.exp ((((if (c : ℕ) = 1 then 2 * η else
      3 * η) : ℝ) : ℂ) * Complex.I)) : ℂ) = (ρ₀ : ℂ) * Complex.exp ((((((if (c : ℕ) = 1 then 2 * η
      else 3 * η) : ℝ)) : ℝ) : ℂ) * Complex.I)) :=
    fun c => ⟨δ, hδ, rfl⟩
  have hsub : ∀ {c : ℕ} {T : Finset ℕ}, T ⊆ Finset.range (if c = 2 then n - 3 else n - 2) →
      T ⊆ Finset.range (n - 2) := by
    intro c T h
    refine h.trans ?_
    intro k hk
    rw [Finset.mem_range] at hk ⊢
    split_ifs at hk <;> omega
  by_cases hcc : c = c'
  · subst hcc
    have hTT : T' ≠ T := fun h => hne (by rw [h])
    obtain ⟨k, hk, hiff, u, hu, h1, h2⟩ := pt_diff (z := z) (n := n - 2) hz1
      (hsub hT') (hsub hT) hTT
    rw [hzn] at hu
    have hρn : ((n - 2 : ℕ) : ℝ) * ρ ≤ n * ρ := mul_le_mul_of_nonneg_right hnn hρ.le
    obtain ⟨ψ, hψ, hpol⟩ := pol_one_add hη' hη'2 (u := u) (by linarith)
    have hmul := pol_mul (pol_pow hρ hz k) hpol
    have hdiff : ((if (c : ℕ) = 0 then (0 : ℂ) else if (c : ℕ) = 1 then (1 : ℂ) else ((1 / (2 *
        Real.cos η) : ℝ) : ℂ) * Complex.exp ((η : ℂ) * Complex.I)) + ((δ : ℂ) * Complex.exp ((((if
        (c : ℕ) = 1 then 2 * η else 3 * η) : ℝ) : ℂ) * Complex.I)) * (∑ k ∈ Finset.range (n - 2),
        if k ∈ T' then z ^ k else 0)) - ((if (c : ℕ) = 0 then (0 : ℂ) else if (c : ℕ) = 1 then (1 :
        ℂ) else ((1 / (2 * Real.cos η) : ℝ) : ℂ) * Complex.exp ((η : ℂ) * Complex.I)) + ((δ : ℂ) *
        Complex.exp ((((if (c : ℕ) = 1 then 2 * η else 3 * η) : ℝ) : ℂ) * Complex.I)) * (∑ k ∈
        Finset.range (n - 2), if k ∈ T then z ^ k else 0))
        = ((δ : ℂ) * Complex.exp ((((if (c : ℕ) = 1 then 2 * η else 3 * η) : ℝ) : ℂ) * Complex.I))
          * ((∑ k ∈ Finset.range (n - 2), if k ∈ T' then z ^ k else 0) - (∑ k ∈ Finset.range (n -
              2), if k ∈ T then z ^ k else 0)) := by
      ring
    have hk4 : c = 2 → k + 4 ≤ n := by
      intro h2c
      have hkm : k ∈ T ∨ k ∈ T' := by
        by_cases hkT : k ∈ T
        · exact Or.inl hkT
        · exact Or.inr (by tauto)
      rcases hkm with hm | hm
      · have := hT hm
        rw [if_pos h2c, Finset.mem_range] at this
        omega
      · have := hT' hm
        rw [if_pos h2c, Finset.mem_range] at this
        omega
    have hnom : (((c : ℕ) = 0 ∧ (((((if (c : ℕ) = 1 then 2 * η else 3 * η) : ℝ) + k * (2 * η) + (if
        k ∈ T then π else 0)) : ℝ) = 0 ∨ ((((if (c : ℕ) = 1 then 2 * η else 3 * η) : ℝ) + k * (2 *
        η) + (if k ∈ T then π else 0)) : ℝ) = η ∨ ∃ κ₀ : ℕ, κ₀ + 3 ≤ n ∧ ((((if (c : ℕ) = 1 then 2
        * η else 3 * η) : ℝ) + k * (2 * η) + (if k ∈ T then π else 0)) : ℝ) = 3 * η + κ₀ * (2 * η)
        + (if κ₀ ∈ T then π else 0))) ∨ ((c : ℕ) = 1 ∧ (((((if (c : ℕ) = 1 then 2 * η else 3 * η) :
        ℝ) + k * (2 * η) + (if k ∈ T then π else 0)) : ℝ) = π ∨ ((((if (c : ℕ) = 1 then 2 * η else
        3 * η) : ℝ) + k * (2 * η) + (if k ∈ T then π else 0)) : ℝ) = π - η ∨ ∃ κ₀ : ℕ, κ₀ + 3 ≤ n ∧
        ((((if (c : ℕ) = 1 then 2 * η else 3 * η) : ℝ) + k * (2 * η) + (if k ∈ T then π else 0)) :
        ℝ) = 2 * η + κ₀ * (2 * η) + (if κ₀ ∈ T then π else 0))) ∨ ((c : ℕ) = 2 ∧ (((((if (c : ℕ) =
        1 then 2 * η else 3 * η) : ℝ) + k * (2 * η) + (if k ∈ T then π else 0)) : ℝ) = η + π ∨
        ((((if (c : ℕ) = 1 then 2 * η else 3 * η) : ℝ) + k * (2 * η) + (if k ∈ T then π else 0)) :
        ℝ) = -η ∨ ∃ κ₀ : ℕ, κ₀ + 4 ≤ n ∧ ((((if (c : ℕ) = 1 then 2 * η else 3 * η) : ℝ) + k * (2 *
        η) + (if k ∈ T then π else 0)) : ℝ) = 3 * η + κ₀ * (2 * η) + (if κ₀ ∈ T then π else 0))))
        := by
      interval_cases c
      · exact Or.inl ⟨rfl, Or.inr (Or.inr ⟨k, by omega, by simp⟩)⟩
      · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr ⟨k, by omega, by simp⟩)⟩)
      · exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr ⟨k, hk4 rfl, by simp⟩)⟩)
    refine ⟨((if (c : ℕ) = 1 then 2 * η else 3 * η) : ℝ) + k * (2 * η) + (if k ∈ T then π else 0),
        ψ, hψ, ?_, hnom⟩
    by_cases hkT' : k ∈ T'
    · have hkT : k ∉ T := hiff.mp hkT'
      rw [if_neg hkT, hdiff, h1 hkT']
      have := pol_mul (hE c) hmul
      have e : ((if (c : ℕ) = 1 then 2 * η else 3 * η) : ℝ) + ((k : ℝ) * (2 * η) + ψ) = ((if (c :
          ℕ) = 1 then 2 * η else 3 * η) : ℝ) + k * (2 * η) + 0 + ψ := by ring
      rwa [e] at this
    · have hkT : k ∈ T := by tauto
      rw [if_pos hkT, hdiff, h2 hkT']
      have := pol_mul (hE c) (pol_neg hmul)
      have e : ((if (c : ℕ) = 1 then 2 * η else 3 * η) : ℝ) + ((k : ℝ) * (2 * η) + ψ + π) = ((if (c
          : ℕ) = 1 then 2 * η else 3 * η) : ℝ) + k * (2 * η) + π + ψ := by ring
      rwa [e] at this
  · obtain ⟨d, hpol, hnorm, hcase⟩ := ctr_dir hη hη2 hc hc' hcc
    set w : ℂ := ((δ : ℂ) * Complex.exp ((((if (c' : ℕ) = 1 then 2 * η else 3 * η) : ℝ) : ℂ) *
        Complex.I)) * (∑ k ∈ Finset.range (n - 2), if k ∈ T' then z ^ k else 0)
      - ((δ : ℂ) * Complex.exp ((((if (c : ℕ) = 1 then 2 * η else 3 * η) : ℝ) : ℂ) * Complex.I)) *
          (∑ k ∈ Finset.range (n - 2), if k ∈ T then z ^ k else 0) with hw
    have hb : ∀ (c : ℕ) (T : Finset ℕ),
        ‖((δ : ℂ) * Complex.exp ((((if (c : ℕ) = 1 then 2 * η else 3 * η) : ℝ) : ℂ) * Complex.I)) *
            (∑ k ∈ Finset.range (n - 2), if k ∈ T then z ^ k else 0)‖ ≤ δ * n := by
      intro c T
      rw [norm_mul, pol_norm_eq hδ rfl]
      have := pt_norm hz1 (n - 2) T
      nlinarith
    have hwn : ‖w‖ ≤ δ * n + δ * n := by
      rw [hw]
      exact (norm_sub_le _ _).trans (add_le_add (hb c' T') (hb c T))
    obtain ⟨ψ, hψ, hp⟩ := pol_far hη' hη'2 hpol hnorm (w := w) (by nlinarith)
    have hdiff : ((if (c' : ℕ) = 0 then (0 : ℂ) else if (c' : ℕ) = 1 then (1 : ℂ) else ((1 / (2 *
        Real.cos η) : ℝ) : ℂ) * Complex.exp ((η : ℂ) * Complex.I)) + ((δ : ℂ) * Complex.exp ((((if
        (c' : ℕ) = 1 then 2 * η else 3 * η) : ℝ) : ℂ) * Complex.I)) * (∑ k ∈ Finset.range (n - 2),
        if k ∈ T' then z ^ k else 0)) - ((if (c : ℕ) = 0 then (0 : ℂ) else if (c : ℕ) = 1 then (1 :
        ℂ) else ((1 / (2 * Real.cos η) : ℝ) : ℂ) * Complex.exp ((η : ℂ) * Complex.I)) + ((δ : ℂ) *
        Complex.exp ((((if (c : ℕ) = 1 then 2 * η else 3 * η) : ℝ) : ℂ) * Complex.I)) * (∑ k ∈
        Finset.range (n - 2), if k ∈ T then z ^ k else 0))
        = (if (c' : ℕ) = 0 then (0 : ℂ) else if (c' : ℕ) = 1 then (1 : ℂ) else ((1 / (2 * Real.cos
            η) : ℝ) : ℂ) * Complex.exp ((η : ℂ) * Complex.I)) - (if (c : ℕ) = 0 then (0 : ℂ) else
            if (c : ℕ) = 1 then (1 : ℂ) else ((1 / (2 * Real.cos η) : ℝ) : ℂ) * Complex.exp ((η :
            ℂ) * Complex.I)) + w := by
      simp only [hw]; ring
    refine ⟨d, ψ, hψ, by rw [hdiff]; exact hp, ?_⟩
    rcases hcase with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rcases h with h | h
      · exact Or.inl ⟨rfl, Or.inl h⟩
      · exact Or.inl ⟨rfl, Or.inr (Or.inl h)⟩
    · rcases h with h | h
      · exact Or.inr (Or.inl ⟨rfl, Or.inl h⟩)
      · exact Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl h)⟩)
    · rcases h with h | h
      · exact Or.inr (Or.inr ⟨rfl, Or.inl h⟩)
      · exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl h)⟩)

set_option maxHeartbeats 1000000 in
lemma upper2 {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℂ, S.card = 2 ^ (n - 1) + 2 ^ (n - 3) ∧
      ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → r ≠ q →
        EuclideanGeometry.angle p q r < π - 2 * (π / (2 * n - 1)) + ε := by
  classical
  have hπ := Real.pi_pos
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnR : (0 : ℝ) < n := by linarith
  set η : ℝ := π / (2 * n - 1) with hηdef
  have hden : (0 : ℝ) < 2 * n - 1 := by linarith
  have hη : 0 < η := by positivity
  have hM : 2 * (n : ℝ) * η - η = π := by rw [hηdef]; field_simp
  have hη5 : 5 * η ≤ π := by nlinarith
  have hη2 : η < π / 2 := by linarith
  set η' : ℝ := min ε η / 4 with hη'def
  have hm : 0 < min ε η := lt_min hε hη
  have hη' : 0 < η' := by positivity
  have hη'ε : 4 * η' ≤ ε := by rw [hη'def]; linarith [min_le_left ε η]
  have hη'η : 4 * η' ≤ η := by rw [hη'def]; linarith [min_le_right ε η]
  have hsin : 0 < Real.sin η' := Real.sin_pos_of_pos_of_lt_pi hη' (by linarith)
  set ρ : ℝ := Real.sin η' / (2 * n) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ2 : 2 * (n * ρ) = Real.sin η' := by rw [hρdef]; field_simp
  have hρ1 : ρ ≤ 1 := by
    have := Real.sin_le_one η'
    nlinarith
  set δ : ℝ := Real.sin η' / (8 * n) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ2 : 8 * (n * δ) = Real.sin η' := by rw [hδdef]; field_simp
  set z : ℂ := (ρ : ℂ) * Complex.exp (((2 * η : ℝ) : ℂ) * Complex.I) with hz
  set I : Finset (ℕ × Finset ℕ) :=
    ((Finset.range 2) ×ˢ (Finset.range (n - 2)).powerset) ∪
      (({2} : Finset ℕ) ×ˢ (Finset.range (n - 3)).powerset) with hI
  have hImem : ∀ i ∈ I, i.1 ≤ 2 ∧ i.2 ⊆ Finset.range (if i.1 = 2 then n - 3 else n - 2) := by
    intro i hi
    rw [hI, Finset.mem_union, Finset.mem_product, Finset.mem_product, Finset.mem_range,
      Finset.mem_powerset, Finset.mem_powerset, Finset.mem_singleton] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨by omega, ?_⟩
      rw [if_neg (by omega)]; exact h2
    · refine ⟨by omega, ?_⟩
      rw [if_pos h1]; exact h2
  obtain ⟨F, hF⟩ : ∃ F : ℕ × Finset ℕ → ℂ, ∀ (c : ℕ) (T : Finset ℕ),
      F (c, T) = ((if (c : ℕ) = 0 then (0 : ℂ) else if (c : ℕ) = 1 then (1 : ℂ) else ((1 / (2 *
          Real.cos η) : ℝ) : ℂ) * Complex.exp ((η : ℂ) * Complex.I)) + ((δ : ℂ) * Complex.exp
          ((((if (c : ℕ) = 1 then 2 * η else 3 * η) : ℝ) : ℂ) * Complex.I)) * (∑ k ∈ Finset.range
          (n - 2), if k ∈ T then z ^ k else 0)) := ⟨fun i => ((if (i.1 : ℕ) = 0 then (0 : ℂ) else
          if (i.1 : ℕ) = 1 then (1 : ℂ) else ((1 / (2 * Real.cos η) : ℝ) : ℂ) * Complex.exp ((η :
          ℂ) * Complex.I)) + ((δ : ℂ) * Complex.exp ((((if (i.1 : ℕ) = 1 then 2 * η else 3 * η) :
          ℝ) : ℂ) * Complex.I)) * (∑ k ∈ Finset.range (n - 2), if k ∈ i.2 then z ^ k else 0)), fun
          _ _ => rfl⟩
  have hray : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ ν ψ : ℝ, |ψ| ≤ η' ∧
      (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ((F j - F i) : ℂ) = (ρ₀ : ℂ) * Complex.exp ((((ν + ψ) : ℝ) : ℂ) *
          Complex.I)) ∧ (((i.1 : ℕ) = 0 ∧ ((ν : ℝ) = 0 ∨ (ν : ℝ) = η ∨ ∃ κ₀ : ℕ, κ₀ + 3 ≤ n ∧ (ν :
          ℝ) = 3 * η + κ₀ * (2 * η) + (if κ₀ ∈ i.2 then π else 0))) ∨ ((i.1 : ℕ) = 1 ∧ ((ν : ℝ) = π
          ∨ (ν : ℝ) = π - η ∨ ∃ κ₀ : ℕ, κ₀ + 3 ≤ n ∧ (ν : ℝ) = 2 * η + κ₀ * (2 * η) + (if κ₀ ∈ i.2
          then π else 0))) ∨ ((i.1 : ℕ) = 2 ∧ ((ν : ℝ) = η + π ∨ (ν : ℝ) = -η ∨ ∃ κ₀ : ℕ, κ₀ + 4 ≤
          n ∧ (ν : ℝ) = 3 * η + κ₀ * (2 * η) + (if κ₀ ∈ i.2 then π else 0)))) := by
    rintro ⟨c, T⟩ hi ⟨c', T'⟩ hj hne
    rw [hF, hF]
    obtain ⟨a1, a2⟩ := hImem _ hi
    obtain ⟨b1, b2⟩ := hImem _ hj
    exact ray hη hη2 hη' (by linarith) hρ hρ1 hρ2.le hδ hδ2.le hz a1 b1 a2 b2 hne
  have hinj : Set.InjOn F (I : Set (ℕ × Finset ℕ)) := by
    intro i hi j hj he
    by_contra hne
    obtain ⟨ν, ψ, -, hpol, -⟩ := hray i hi j hj hne
    exact pol_ne_zero hpol (by rw [he, sub_self])
  have hcard : I.card = 2 ^ (n - 1) + 2 ^ (n - 3) := by
    rw [hI, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
      Finset.card_powerset, Finset.card_powerset, Finset.card_range, Finset.card_range,
      Finset.card_range, Finset.card_singleton]
    · have : n - 1 = (n - 2) + 1 := by omega
      rw [this, pow_succ]; ring
    · rw [Finset.disjoint_left]
      intro i h1 h2
      rw [Finset.mem_product, Finset.mem_range] at h1
      rw [Finset.mem_product, Finset.mem_singleton] at h2
      omega
  refine ⟨I.image F, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hcard]
  · intro p hp q hq r hr hpq hrq
    obtain ⟨ip, hip, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨iq, hiq, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨ir, hir, rfl⟩ := Finset.mem_image.mp hr
    have hpq' : iq ≠ ip := fun h => hpq (by rw [h])
    have hrq' : iq ≠ ir := fun h => hrq (by rw [h])
    obtain ⟨ν1, ψ1, hψ1, hpol1, hnom1⟩ := hray iq hiq ip hip hpq'
    obtain ⟨ν2, ψ2, hψ2, hpol2, hnom2⟩ := hray iq hiq ir hir hrq'
    have hg := good hη hn hM hnom1 hnom2
    obtain ⟨x1, x2⟩ := abs_le.mp hψ1
    obtain ⟨y1, y2⟩ := abs_le.mp hψ2
    have hle : EuclideanGeometry.angle (F ip) (F iq) (F ir) ≤ π - 2 * η + 2 * η' := by
      refine angle_le hpol1 hpol2 (by linarith) ?_
      rcases hg with h | h | h
      · left
        obtain ⟨g1, g2⟩ := abs_le.mp h
        rw [abs_le]; constructor <;> linarith
      · right; left
        obtain ⟨g1, g2⟩ := abs_le.mp h
        rw [abs_le]; constructor <;> linarith
      · right; right
        obtain ⟨g1, g2⟩ := abs_le.mp h
        rw [abs_le]; constructor <;> linarith
    linarith

lemma minimax_eq {N : ℕ} {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ π)
    (hL : ∀ S : Finset ℂ, S.card = N → ∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S, x ≠ z ∧ y ≠ z ∧ x ≠ y ∧
      v ≤ EuclideanGeometry.angle x z y)
    (hU : ∀ ε : ℝ, 0 < ε → ∃ S : Finset ℂ, N ≤ S.card ∧ ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S,
      p ≠ q → r ≠ q → EuclideanGeometry.angle p q r < v + ε) :
    SendovResearch.minimaxAngle N = v := by
  unfold SendovResearch.minimaxAngle
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨⟨hv0, hv1⟩, hL⟩
  · rintro α ⟨-, hα⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨S, hc, hS⟩ := hU (α - v) (by linarith)
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hc
    obtain ⟨x, hx, z, hz, y, hy, hxz, hyz, -, hle⟩ := hα t htc
    have := hS x (hts hx) z (hts hz) y (hts hy) hxz hyz
    linarith

end SendovConstructions


/-!
Equal angular sectors for the nine-point case of Sendov's inequality.
Two incident directed edges at circular cell distance five can satisfy the
strict 5π/7 threshold only when their within-cell offsets are strictly
ordered. Opposite orientations of one chord have identical offsets.
-/

namespace SendovNine

open Real

private noncomputable def η : ℝ := π / 7

private def Polar (z : ℂ) (a : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ z = (r : ℂ) * Complex.exp ((a : ℂ) * Complex.I)

def opposite (a : Fin 14) : Fin 14 := a + 7

def cellDiff (a b : Fin 14) : ℕ := (b.val + 14 - a.val) % 14

private theorem opposite_formula (a : Fin 14) :
    (opposite a).val = if a.val < 7 then a.val + 7 else a.val - 7 := by
  change (a.val + 7) % 14 = _
  split_ifs <;> omega

private theorem opposite_twice (a : Fin 14) : opposite (opposite a) = a := by
  apply Fin.ext
  simp only [opposite_formula]
  split_ifs <;> omega

private theorem Polar.neg_add {z : ℂ} {a : ℝ} (h : Polar z a) : Polar (-z) (a + π) := by
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨r, hr, ?_⟩
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private theorem Polar.neg_sub {z : ℂ} {a : ℝ} (h : Polar z a) : Polar (-z) (a - π) := by
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨r, hr, ?_⟩
  push_cast
  rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

private theorem Polar.period {z : ℂ} {a : ℝ} (h : Polar z a) : Polar z (a + 2 * π) := by
  have he := h.neg_add.neg_add
  rwa [neg_neg, show a + π + π = a + 2 * π by ring] at he

private theorem polar_opposite {z : ℂ} {a : Fin 14} {u : ℝ}
    (h : Polar z ((a.val : ℝ) * η + u)) : Polar (-z) (((opposite a).val : ℝ) * η + u) := by
  rw [opposite_formula]
  split_ifs with hlt
  · push_cast
    rw [show ((a.val : ℝ) + 7) * η + u = (a.val : ℝ) * η + u + π by unfold η; ring]
    exact h.neg_add
  · rw [Nat.cast_sub (Nat.le_of_not_gt hlt)]
    push_cast
    rw [show ((a.val : ℝ) - 7) * η + u = (a.val : ℝ) * η + u - π by unfold η; ring]
    exact h.neg_sub

private theorem exists_cell {z : ℂ} (hz : z ≠ 0) :
    ∃ (b : Fin 14) (u : ℝ), 0 ≤ u ∧ u < η ∧ Polar z ((b.val : ℝ) * η + u) := by
  have base : Polar z z.arg :=
    ⟨‖z‖, norm_pos_iff.mpr hz, (Complex.norm_mul_exp_arg_mul_I z).symm⟩
  have canon : ∃ φ ∈ Set.Ico (0 : ℝ) (2 * π), Polar z φ := by
    by_cases h : 0 ≤ z.arg
    · exact ⟨z.arg, ⟨h, by linarith [Complex.arg_le_pi z, pi_pos]⟩, base⟩
    · exact ⟨z.arg + 2*π, ⟨by linarith [Complex.neg_pi_lt_arg z, pi_pos], by linarith⟩, base.period⟩
  obtain ⟨φ, ⟨h0, h2⟩, hf⟩ := canon
  have hη : 0 < η := by unfold η; positivity
  let j : ℕ := ⌊φ / η⌋₊
  have hj : j < 14 := by
    apply (Nat.floor_lt (div_nonneg h0 hη.le)).mpr
    rw [div_lt_iff₀ hη]
    norm_num
    unfold η
    linarith
  have hl := (le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg h0 hη.le))
  have hu := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one (φ / η))
  refine ⟨⟨j, hj⟩, φ - (j : ℝ) * η, ?_, ?_, ?_⟩
  · exact sub_nonneg.mpr hl
  · dsimp [j]; linarith
  · simpa using hf

private theorem angle_of_close_lifts {z w : ℂ} {a b : ℝ} (hz : Polar z a) (hw : Polar w b)
    (hl : -π < a - b) (hu : a - b ≤ π) :
    InnerProductGeometry.angle z w = |a - b| := by
  obtain ⟨r, hr, he⟩ := hz
  obtain ⟨s, hs, hf⟩ := hw
  have he' : z = r • Complex.exp ((a : ℂ) * Complex.I) := he.trans Complex.real_smul.symm
  have hf' : w = s • Complex.exp ((b : ℂ) * Complex.I) := hf.trans Complex.real_smul.symm
  rw [he', hf', InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hs, Complex.angle_exp_exp,
    (toIocMod_eq_self _).mpr ⟨hl, by linarith⟩]

private theorem middle_impossible {z w : ℂ} {a b : ℝ} (hz : Polar z a) (hw : Polar w b)
    (hang : InnerProductGeometry.angle z w < 5 * η) :
    ¬ (5 * η ≤ b - a ∧ b - a ≤ 9 * η) := by
  rintro ⟨hl, hu⟩
  have hπ : π = 7 * η := by unfold η; ring
  have pos : 0 < η := by unfold η; positivity
  have h := angle_of_close_lifts hz.neg_add hw (by linarith) (by linarith)
  rw [InnerProductGeometry.angle_neg_left] at h
  have hab : |a + π - b| ≤ 2 * η := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

theorem sector_constraints {z w : ℂ} {a b : Fin 14} {u v : ℝ}
    (hu : 0 ≤ u ∧ u < η) (hv : 0 ≤ v ∧ v < η)
    (hz : Polar z ((a.val : ℝ) * η + u)) (hw : Polar w ((b.val : ℝ) * η + v))
    (hang : InnerProductGeometry.angle z w < 5 * η) :
    (cellDiff a b ≤ 5 ∨ 9 ≤ cellDiff a b) ∧
    (cellDiff a b = 5 → v < u) ∧ (cellDiff a b = 9 → u < v) := by
  have hπ : 14 * η = 2 * π := by unfold η; ring
  have hη : 0 < η := by unfold η; positivity
  have heb : ¬ (5*η ≤ (cellDiff a b : ℝ) * η + (v-u) ∧
      (cellDiff a b : ℝ) * η + (v-u) ≤ 9*η) := by
    by_cases hab : a.val ≤ b.val
    · have h : cellDiff a b + a.val = b.val := by unfold cellDiff; omega
      have e : (cellDiff a b : ℝ) + (a.val : ℝ) = (b.val : ℝ) := by exact_mod_cast h
      have eq : (b.val : ℝ) * η + v - ((a.val : ℝ) * η + u) =
          (cellDiff a b : ℝ) * η + (v-u) := by rw [← e]; ring
      simpa only [eq] using middle_impossible hz hw hang
    · have h : cellDiff a b + a.val = b.val + 14 := by unfold cellDiff; omega
      have e : (cellDiff a b : ℝ) + (a.val : ℝ) = (b.val : ℝ) + 14 := by exact_mod_cast h
      have eq : (b.val : ℝ) * η + v + 2 * π - ((a.val : ℝ) * η + u) =
          (cellDiff a b : ℝ) * η + (v-u) := by
        rw [← hπ]
        linear_combination η * e.symm
      simpa only [eq] using middle_impossible hz hw.period hang
  constructor
  · by_contra! h
    have hlo : (6 : ℝ) ≤ (cellDiff a b : ℝ) := by exact_mod_cast (show 6 ≤ cellDiff a b by omega)
    have hhi : (cellDiff a b : ℝ) ≤ 8 := by exact_mod_cast (show cellDiff a b ≤ 8 by omega)
    apply heb
    constructor <;> nlinarith [hu.1, hu.2, hv.1, hv.2, mul_nonneg (sub_nonneg.mpr hlo) hη.le,
      mul_nonneg (sub_nonneg.mpr hhi) hη.le]
  constructor
  · intro h
    rw [h] at heb
    norm_num only [Nat.cast_ofNat] at heb
    by_contra hn
    apply heb
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  · intro h
    rw [h] at heb
    norm_num only [Nat.cast_ofNat] at heb
    by_contra hn
    apply heb
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

/-- A hypothetical configuration with all angles less than 5π/7 produces a
finite sector assignment and a common real offset on each unoriented edge. -/
theorem exists_sector_assignment (f : Fin 9 ↪ ℂ)
    (h : ∀ p i j, i ≠ p → j ≠ p → i ≠ j →
      EuclideanGeometry.angle (f i) (f p) (f j) < 5 * π / 7) :
    ∃ (B : Fin 9 → Fin 9 → Fin 14) (T : Fin 9 → Fin 9 → ℝ),
      (∀ p i, i ≠ p → B i p = opposite (B p i) ∧ T i p = T p i) ∧
      ∀ p i j, i ≠ p → j ≠ p → i ≠ j →
        (cellDiff (B p i) (B p j) ≤ 5 ∨ 9 ≤ cellDiff (B p i) (B p j)) ∧
        (cellDiff (B p i) (B p j) = 5 → T p j < T p i) ∧
        (cellDiff (B p i) (B p j) = 9 → T p i < T p j) := by
  classical
  have each (p i : Fin 9) (hi : p < i) := exists_cell (sub_ne_zero.mpr (f.injective.ne hi.ne') :
    f i - f p ≠ 0)
  choose c u hn hu hp using each
  let B (p i : Fin 9) := if h : p < i then c p i h else if h : i < p then opposite (c i p h) else 0
  let T (p i : Fin 9) := if h : p < i then u p i h else if h : i < p then u i p h else 0
  have rev (p i : Fin 9) (hi : i ≠ p) : B i p = opposite (B p i) ∧ T i p = T p i := by
    rcases lt_or_gt_of_ne hi with h | h <;> simp [B, T, h, h.not_gt, opposite_twice]
  have direction (p i : Fin 9) (hi : i ≠ p) :
      (0 ≤ T p i ∧ T p i < η) ∧ Polar (f i - f p) (((B p i).val : ℝ) * η + T p i) := by
    rcases lt_or_gt_of_ne hi with h | h
    · simp only [B, T, dif_neg h.not_gt, dif_pos h]
      exact ⟨⟨hn _ _ h, hu _ _ h⟩, by simpa using polar_opposite (hp _ _ h)⟩
    · simp only [B, T, dif_pos h]
      exact ⟨⟨hn _ _ h, hu _ _ h⟩, hp _ _ h⟩
  refine ⟨B, T, rev, ?_⟩
  intro p i j hi hj hij
  obtain ⟨hti, hbi⟩ := direction p i hi
  obtain ⟨htj, hbj⟩ := direction p j hj
  apply sector_constraints hti htj hbi hbj
  change EuclideanGeometry.angle (f i) (f p) (f j) < 5 * η
  rw [show 5 * η = 5 * π / 7 by unfold η; ring]
  exact h p i j hi hj hij

#print axioms exists_sector_assignment

end SendovNine

namespace SendovNine

open Real EuclideanGeometry

private theorem cellDiff_shift (a k : Fin 14) : cellDiff a (a + k) = k.val := by
  change ((a.val + k.val) % 14 + 14 - a.val) % 14 = k.val
  omega

/-- The finite obstruction is stated in the same directed-cell conventions
as the kernel checker. Its proof is the independent finite enumeration. -/
def Obstruction : Prop :=
  ∀ (cell : Fin 9 → Fin 9 → Fin 14) (phase : Fin 9 → Fin 9 → ℝ),
    (∀ p q, p ≠ q → cell q p = cell p q + 7) →
    (∀ p q, phase p q = phase q p) →
    (∀ p x y, p ≠ x → p ≠ y →
      cell p y ≠ cell p x + 6 ∧ cell p y ≠ cell p x + 7 ∧ cell p y ≠ cell p x + 8) →
    (∀ p x y, p ≠ x → p ≠ y → cell p y = cell p x + 9 → phase p x < phase p y) → False

theorem angle_of_obstruction (noNine : Obstruction) (S : Finset ℂ) (hS : 9 ≤ S.card) :
    ∃ x ∈ S, ∃ p ∈ S, ∃ y ∈ S, x ≠ p ∧ y ≠ p ∧ x ≠ y ∧ 5 * π / 7 ≤ angle x p y := by
  classical
  let emb : Fin 9 ↪ ↥S :=
    (Fin.castLEEmb (by simpa using hS : 9 ≤ Fintype.card ↥S)).trans (Fintype.equivFin ↥S).symm.toEmbedding
  let f : Fin 9 ↪ ℂ := emb.trans (Function.Embedding.subtype _)
  have hmem (i) : f i ∈ S := (emb i).property
  by_contra! h
  obtain ⟨cell, phase, hrev, ht⟩ := exists_sector_assignment f (fun p i j hi hj hij =>
    h _ (hmem i) _ (hmem p) _ (hmem j) (f.injective.ne hi) (f.injective.ne hj) (f.injective.ne hij))
  apply noNine cell phase (fun p q h => (hrev p q h.symm).1)
  · intro p q
    by_cases e : p = q
    · simp [e]
    · exact (hrev q p e).2
  · intro p x y hpx hpy
    have hd : cellDiff (cell p x) (cell p y) ≤ 5 ∨ 9 ≤ cellDiff (cell p x) (cell p y) := by
      by_cases e : x = y
      · subst y; left; simp [cellDiff]
      · exact (ht p x y hpx.symm hpy.symm e).1
    refine ⟨?_, ?_, ?_⟩ <;> intro he <;> rw [he, cellDiff_shift] at hd <;> norm_num at hd
  · intro p x y hpx hpy he
    have hd : cellDiff (cell p x) (cell p y) = 9 := by rw [he, cellDiff_shift]; decide
    have e : x ≠ y := by rintro rfl; simp [cellDiff] at hd
    exact (ht p x y hpx.symm hpy.symm e).2.2 hd

#print axioms angle_of_obstruction

end SendovNine

namespace SendovResearch

open Real EuclideanGeometry

theorem nine_ten_of_obstruction (hc : SendovNine.Obstruction) {N : ℕ} (hN : 9 ≤ N) (hN' : N ≤ 10) :
    minimaxAngle N = 5 * π / 7 := by
  apply SendovConstructions.minimax_eq (by linarith [pi_pos]) (by linarith [pi_pos])
  · intro S hs
    exact SendovNine.angle_of_obstruction hc S (hs ▸ hN)
  · intro ε hε
    obtain ⟨S, hs, hm⟩ := SendovConstructions.upper2 (n := 4) (by decide) hε
    refine ⟨S, by omega, ?_⟩
    have e : π - 2 * (π / 7) = 5 * π / 7 := by ring
    norm_num only [Nat.cast_ofNat] at hm
    rwa [e] at hm

end SendovResearch

#print axioms SendovResearch.nine_ten_of_obstruction


/-! This standalone kernel-checked obstruction at nine points uses the 28 local
masks and their sorted-clique classification from the masks auxiliary, and
the strict-phase decision certificates from the general auxiliary. The
certification uses only finite Boolean reduction and strict real order. -/


/-!
The 28 maximal masks for the 14 directional cells in the nine-point Sendov
bound. A direction pattern with no pair at cyclic gaps 6, 7, or 8 lies in
one of these masks. Reversing a chord adds 7 to its cell, so two vertices
cannot use the same mask.
-/

namespace SendovMasks

private def maskWords : List (BitVec 14) :=
  [0x3f00, 0x007e, 0x3e01, 0x00fc, 0x3c03, 0x01f8, 0x3807, 0x03f0,
   0x300f, 0x07e0, 0x3108, 0x0462, 0x201f, 0x0fc0, 0x2118, 0x0c42,
   0x2310, 0x0846, 0x2211, 0x08c4, 0x003f, 0x1f80, 0x0231, 0x1884,
   0x0621, 0x108c, 0x0423, 0x1188]

private theorem maskWords_length : maskWords.length = 28 := rfl

/-- Cells 0 through 13 are represented by the bits from least to most significant.
The mask indices follow the enumeration in `check_masks.py`. -/
def maskWord (m : Fin 28) : BitVec 14 :=
  maskWords[m.val]'(by simpa only [maskWords_length] using m.isLt)

def MaskRow (m : Fin 28) (c : Fin 14) : Prop := (maskWord m).getLsbD c.val = true

private def isValid (w : BitVec 14) : Bool :=
  (w &&& w.rotateRight 6 == 0) && (w &&& w.rotateRight 7 == 0) &&
    (w &&& w.rotateRight 8 == 0)

private def isCovered (w : BitVec 14) : Bool :=
  maskWords.any fun m => w &&& m == w

private def coverCheck (block : Fin 16) : Bool :=
  (List.range 1024).all fun offset =>
    let w := BitVec.ofNat 14 (1024 * block.val + offset)
    !isValid w || isCovered w

private theorem coverCheck_all (block : Fin 16) : coverCheck block = true := by
  fin_cases block <;> decide +kernel

private theorem covered_by_mask (w : BitVec 14) (hw : isValid w = true) :
    ∃ m : Fin 28, w &&& maskWord m = w := by
  have hbound : w.toNat < 2 ^ 14 := w.isLt
  let block : Fin 16 := ⟨w.toNat / 1024, by omega⟩
  have hcheck := List.all_eq_true.mp (coverCheck_all block) (w.toNat % 1024)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hval : 1024 * block.val + w.toNat % 1024 = w.toNat := by
    dsimp [block]
    omega
  rw [hval, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hcheck
  have hcovered : isCovered w = true := by simpa only [hw, Bool.not_true, Bool.false_or] using hcheck
  obtain ⟨word, hword, heq⟩ := List.any_eq_true.mp hcovered
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hword
  exact ⟨⟨i, maskWords_length ▸ hi⟩, beq_iff_eq.mp heq⟩

private def wordOf (bits : Fin 14 → Bool) : BitVec 14 :=
  (BitVec.ofBoolListLE (List.ofFn bits)).cast List.length_ofFn

private theorem wordOf_getLsbD (bits : Fin 14 → Bool) (c : Fin 14) :
    (wordOf bits).getLsbD c.val = bits c := by
  simp only [wordOf, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, c.isLt, dif_pos, Option.getD_some]

private theorem rotateRight_cell (w : BitVec 14) (c d : Fin 14) :
    (w.rotateRight d.val).getLsbD c.val = w.getLsbD (c + d).val := by
  simp only [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt d.isLt, Fin.val_add]
  by_cases h : c.val < 14 - d.val
  · have hmod : (c.val + d.val) % 14 = d.val + c.val := by omega
    simp [h, hmod]
  · have hmod : (c.val + d.val) % 14 = c.val - (14 - d.val) := by omega
    simp [h, c.isLt, hmod]

private theorem and_rotateRight_eq_zero_iff (w : BitVec 14) (d : Fin 14) :
    w &&& w.rotateRight d.val = 0#14 ↔
      ∀ c : Fin 14, w.getLsbD c.val = true → w.getLsbD (c + d).val = false := by
  constructor
  · intro h c hc
    have hbit := congrArg (fun v : BitVec 14 => v.getLsbD c.val) h
    simpa only [BitVec.getLsbD_and, rotateRight_cell, BitVec.getLsbD_zero, hc, Bool.true_and]
      using hbit
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let c : Fin 14 := ⟨i, hi⟩
    change (w &&& w.rotateRight d.val).getLsbD c.val = (0#14).getLsbD c.val
    rw [BitVec.getLsbD_and, rotateRight_cell, BitVec.getLsbD_zero]
    cases hc : w.getLsbD c.val with
    | false => rfl
    | true => simpa only [Bool.true_and] using h c hc

/-- The occupied cells at one vertex fit in a mask if they avoid gaps 6, 7, and 8. -/
theorem exists_mask (occupied : Fin 14 → Prop)
    (hsep : ∀ c d, d = 6 ∨ d = 7 ∨ d = 8 → occupied c → ¬ occupied (c + d)) :
    ∃ m : Fin 28, ∀ c, occupied c → MaskRow m c := by
  classical
  let w := wordOf (fun c => decide (occupied c))
  have hw (c : Fin 14) : w.getLsbD c.val = true ↔ occupied c := by
    change (wordOf (fun c => decide (occupied c))).getLsbD c.val = true ↔ occupied c
    rw [wordOf_getLsbD, decide_eq_true_eq]
  have hclear (d : Fin 14) (hd : d = 6 ∨ d = 7 ∨ d = 8) :
      w &&& w.rotateRight d.val = 0 := by
    apply (and_rotateRight_eq_zero_iff w d).mpr
    intro c hc
    exact Bool.eq_false_iff.mpr (fun h => hsep c d hd ((hw c).mp hc) ((hw (c + d)).mp h))
  have h6 : w &&& w.rotateRight 6 = 0 := hclear 6 (Or.inl rfl)
  have h7 : w &&& w.rotateRight 7 = 0 := hclear 7 (Or.inr (Or.inl rfl))
  have h8 : w &&& w.rotateRight 8 = 0 := hclear 8 (Or.inr (Or.inr rfl))
  have hvalid : isValid w = true := by simp [isValid, h6, h7, h8]
  obtain ⟨m, hm⟩ := covered_by_mask w hvalid
  refine ⟨m, fun c hc => ?_⟩
  have hbit := congrArg (fun v : BitVec 14 => v.getLsbD c.val) hm
  simpa only [MaskRow, BitVec.getLsbD_and, (hw c).mpr hc, Bool.true_and] using hbit

private theorem maskWords_valid : maskWords.all isValid = true := by decide +kernel

theorem maskRow_not_opposite {m : Fin 28} {c : Fin 14} (hc : MaskRow m c) :
    ¬ MaskRow m (c + 7) := by
  have hm : maskWord m ∈ maskWords := List.getElem_mem _
  have hvalid := List.all_eq_true.mp maskWords_valid (maskWord m) hm
  have h7 : maskWord m &&& (maskWord m).rotateRight 7 = 0 := by
    simp only [isValid, Bool.and_eq_true, beq_iff_eq] at hvalid
    exact hvalid.1.2
  have h := (and_rotateRight_eq_zero_iff (maskWord m) 7).mp h7 c hc
  exact Bool.eq_false_iff.mp h

/-- Assign masks to the nine vertices. Opposite orientations of each chord force
the assigned masks to be distinct. -/
theorem exists_masks (cell : Fin 9 → Fin 9 → Fin 14)
    (opposite : ∀ p q, p ≠ q → cell q p = cell p q + 7)
    (separated : ∀ p x y, p ≠ x → p ≠ y →
      cell p y ≠ cell p x + 6 ∧ cell p y ≠ cell p x + 7 ∧ cell p y ≠ cell p x + 8) :
    ∃ v : Fin 9 → Fin 28, Function.Injective v ∧ ∀ p q, p ≠ q → MaskRow (v p) (cell p q) := by
  have covers (p : Fin 9) : ∃ m, ∀ q, p ≠ q → MaskRow m (cell p q) := by
    let occupied (c : Fin 14) := ∃ q, p ≠ q ∧ cell p q = c
    have hsep : ∀ c d, d = 6 ∨ d = 7 ∨ d = 8 → occupied c → ¬ occupied (c + d) := by
      rintro c d hd ⟨x, hpx, rfl⟩ ⟨y, hpy, hy⟩
      obtain ⟨h6, h7, h8⟩ := separated p x y hpx hpy
      rcases hd with rfl | rfl | rfl
      · exact h6 hy
      · exact h7 hy
      · exact h8 hy
    obtain ⟨m, hm⟩ := exists_mask occupied hsep
    exact ⟨m, fun q hq => hm _ ⟨q, hq, rfl⟩⟩
  choose v hv using covers
  refine ⟨v, ?_, hv⟩
  intro p q heq
  by_contra hpq
  have hf := hv p q hpq
  have hr := hv q p (Ne.symm hpq)
  rw [← heq, opposite p q hpq] at hr
  exact maskRow_not_opposite hf hr

/-- Reindex an injective mask assignment by increasing mask index. -/
theorem exists_sort {v : Fin 9 → Fin 28} (hv : Function.Injective v) :
    ∃ e : Equiv.Perm (Fin 9), StrictMono (v ∘ e) :=
  ⟨Tuple.sort v, (Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Tuple.sort v).injective)⟩

/-- Two masks are adjacent when they contain opposite orientations of a cell. -/
def adjacent (i j : Fin 28) : Bool :=
  (List.finRange 14).any fun c =>
    (maskWord i).getLsbD c.val && (maskWord j).getLsbD (c + 7).val

/-- Enumerate increasing cliques of the given size from the available masks. -/
def cliques : Nat → List (Fin 28) → List (List (Fin 28))
  | 0, _ => [[]]
  | k + 1, pool => pool.flatMap fun m =>
      (cliques k (pool.filter fun j => decide (m < j) && adjacent m j)).map (m :: ·)

private theorem mem_cliques_of_pairwise {pool tags : List (Fin 28)}
    (hsub : tags ⊆ pool) (hpair : tags.Pairwise fun i j => i < j ∧ adjacent i j = true) :
    tags ∈ cliques tags.length pool := by
  induction tags generalizing pool with
  | nil => simp [cliques]
  | cons m tags ih =>
    obtain ⟨hm, htags⟩ := List.pairwise_cons.mp hpair
    have hfilter : tags ⊆ pool.filter (fun j => decide (m < j) && adjacent m j) := by
      intro i hi
      obtain ⟨hlt, hadj⟩ := hm i hi
      exact List.mem_filter.mpr ⟨hsub (List.mem_cons_of_mem _ hi), by simp [hlt, hadj]⟩
    rw [List.length_cons, cliques, List.mem_flatMap]
    exact ⟨m, hsub List.mem_cons_self, List.mem_map.mpr ⟨tags, ih hfilter htags, rfl⟩⟩

/-- The masks of a sorted vertex assignment appear in the clique enumeration. -/
theorem sorted_masks_mem_cliques {cell : Fin 9 → Fin 9 → Fin 14} {v : Fin 9 → Fin 28}
    {e : Equiv.Perm (Fin 9)} (hmono : StrictMono (v ∘ e))
    (hrev : ∀ p q, p ≠ q → cell q p = cell p q + 7)
    (hrows : ∀ p q, p ≠ q → MaskRow (v p) (cell p q)) :
    List.ofFn (v ∘ e) ∈ cliques 9 (List.finRange 28) := by
  have hpair : (List.ofFn (v ∘ e)).Pairwise (fun i j => i < j ∧ adjacent i j = true) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    refine ⟨hmono hij, ?_⟩
    have hpq := e.injective.ne hij.ne
    have hf := hrows (e i) (e j) hpq
    have hr := hrows (e j) (e i) hpq.symm
    rw [hrev (e i) (e j) hpq] at hr
    refine List.any_eq_true.mpr ⟨cell (e i) (e j), List.mem_finRange _, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨hf, hr⟩
  have hsub : List.ofFn (v ∘ e) ⊆ List.finRange 28 := fun {_} _ => List.mem_finRange _
  simpa only [List.length_ofFn] using mem_cliques_of_pairwise hsub hpair

#print axioms exists_mask
#print axioms exists_masks
#print axioms exists_sort
#print axioms sorted_masks_mem_cliques

end SendovMasks



namespace SendovPhase

abbrev Row := Fin 9 → Nat
abbrev Cell := Fin 9 → Fin 9 → Fin 14
abbrev Phase := Fin 9 → Fin 9 → ℝ

structure Literal where
  p : Fin 9
  q : Fin 9
  c : Fin 14
  deriving DecidableEq, Repr

/-- Encode a statement that the directed chord from `p` to `q` lies in cell `c`. -/
def decode (n : Nat) : Literal :=
  ⟨Fin.ofNat 9 (n / 126), Fin.ofNat 9 ((n / 14) % 9), Fin.ofNat 14 n⟩

structure Frame (rows : Row) (cell : Cell) (phase : Phase) : Prop where
  reverse : ∀ p q, p ≠ q → cell q p = cell p q + 7
  symm : ∀ p q, phase p q = phase q p
  fits : ∀ p q, p ≠ q → (rows p).testBit (cell p q).val = true
  tight : ∀ p x y, p ≠ x → p ≠ y → cell p y = cell p x + 9 → phase p x < phase p y

def TrueLit (cell : Cell) (a : Literal) : Prop := cell a.p a.q = a.c

def amount (phase : Phase) (a : Literal) := phase a.p a.q

def validChoice (rows : Row) (a : Literal) (d : Fin 14) : Bool :=
  (rows a.p).testBit d.val && (rows a.q).testBit (d + 7).val

def forced (rows : Row) (yes no : List Literal) (a : Literal) : Bool :=
  a.p != a.q && (yes.contains a || (List.finRange 14).all (fun d =>
    !validChoice rows a d || no.contains {a with c := d} || d == a.c))

private theorem forced_sound {rows : Row} {cell : Cell} {phase : Phase}
    (F : Frame rows cell phase) {yes no : List Literal}
    (Y : ∀ a ∈ yes, TrueLit cell a) (N : ∀ a ∈ no, ¬TrueLit cell a)
    {a : Literal} (h : forced rows yes no a = true) :
    a.p ≠ a.q ∧ TrueLit cell a := by
  simp only [forced, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true,
    List.contains_iff_mem, List.all_eq_true] at h
  obtain ⟨hne, h | h⟩ := h
  · exact ⟨hne, Y a h⟩
  · refine ⟨hne, ?_⟩
    let d := cell a.p a.q
    have hv : validChoice rows a d = true := by
      have hq := F.fits a.q a.p hne.symm
      rw [F.reverse a.p a.q hne] at hq
      exact Bool.and_eq_true_iff.mpr ⟨F.fits _ _ hne, hq⟩
    have H := h d (List.mem_finRange d)
    simp only [hv, Bool.not_true, Bool.false_eq_true, false_or, beq_iff_eq] at H
    rcases H with H | H
    · exact False.elim (N _ H rfl)
    · exact H

private def rays (a : Literal) : List Literal := [a, ⟨a.q, a.p, a.c + 7⟩]

private def follows (a b : Literal) : Bool :=
  (rays a).any fun u => (rays b).any fun v => u.p == v.p && v.c == u.c + 9

private theorem directed_sound {rows : Row} {cell : Cell} {phase : Phase}
    (F : Frame rows cell phase) {a u : Literal} (ha : a.p ≠ a.q ∧ TrueLit cell a)
    (hu : u ∈ rays a) :
    u.p ≠ u.q ∧ TrueLit cell u ∧ amount phase u = amount phase a := by
  simp only [rays, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact ⟨ha.1, ha.2, rfl⟩
  · exact ⟨ha.1.symm, (F.reverse _ _ ha.1).trans (congrArg (· + 7) ha.2), F.symm ..⟩

private theorem follows_sound {rows : Row} {cell : Cell} {phase : Phase}
    (F : Frame rows cell phase) {a b : Literal}
    (ha : a.p ≠ a.q ∧ TrueLit cell a) (hb : b.p ≠ b.q ∧ TrueLit cell b)
    (h : follows a b = true) : amount phase a < amount phase b := by
  simp only [follows, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨u, hu, v, hv, he, hc⟩ := h
  obtain ⟨h₁, h₂, h₃⟩ := directed_sound F ha hu
  obtain ⟨h₄, h₅, h₆⟩ := directed_sound F hb hv
  rw [← h₃, ← h₆]
  unfold amount
  change cell u.p u.q = u.c at h₂
  change cell v.p v.q = v.c at h₅
  rw [← he] at h₄ h₅ ⊢
  exact F.tight _ _ _ h₁ h₄ (h₅.trans (hc.trans (congrArg (· + 9) h₂.symm)))

private def chain (a : Literal) (xs : List Literal) (b : Literal) : Bool :=
  match xs with
  | [] => follows a b
  | x :: tail => follows a x && chain x tail b

private theorem chain_sound {rows : Row} {cell : Cell} {phase : Phase}
    (F : Frame rows cell phase) {a b : Literal} {xs : List Literal}
    (ha : a.p ≠ a.q ∧ TrueLit cell a) (hb : b.p ≠ b.q ∧ TrueLit cell b)
    (hx : ∀ x ∈ xs, x.p ≠ x.q ∧ TrueLit cell x)
    (h : chain a xs b = true) : amount phase a < amount phase b := by
  induction xs generalizing a with
  | nil => exact follows_sound F ha hb h
  | cons x tail ih =>
    obtain ⟨hf, ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h₁, h₂⟩ := List.forall_mem_cons.mp hx
    exact (follows_sound F ha h₁ hf).trans (ih h₁ h₂ ht)

/-- The leaves certify cycles of strict comparisons. At a branch either
value of one equality is retained as a premise for its subtree. -/
inductive Cert where
  | cycle (xs : List Nat)
  | split (value : Nat) (onTrue onFalse : Cert)
  deriving Repr

def verify (rows : Row) (yes no : List Literal) : Cert → Bool
  | .cycle xs =>
    match xs.map decode with
    | [] => false
    | a :: rest => (a :: rest).all (forced rows yes no) && chain a rest a
  | .split v l r =>
    verify rows (decode v :: yes) no l && verify rows yes (decode v :: no) r

theorem verify_sound {rows : Row} {cell : Cell} {phase : Phase}
    (F : Frame rows cell phase) {yes no : List Literal}
    (Y : ∀ a ∈ yes, TrueLit cell a) (N : ∀ a ∈ no, ¬TrueLit cell a)
    (P : Cert) (h : verify rows yes no P = true) : False := by
  induction P generalizing yes no with
  | cycle xs =>
    unfold verify at h
    cases he : xs.map decode with
    | nil => simp [he] at h
    | cons a rest =>
      rw [he] at h
      obtain ⟨hall, hc⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, htail⟩ := List.forall_mem_cons.mp (List.all_eq_true.mp hall)
      exact (lt_irrefl _) (chain_sound F (forced_sound F Y N ha) (forced_sound F Y N ha)
        (fun x hx => forced_sound F Y N (htail x hx)) hc)
  | split v l r ih₁ ih₂ =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    by_cases hv : TrueLit cell (decode v)
    · exact ih₁ (List.forall_mem_cons.mpr ⟨hv, Y⟩) N hl
    · exact ih₂ Y (List.forall_mem_cons.mpr ⟨hv, N⟩) hr

end SendovPhase


namespace SendovPhaseData

open SendovPhase

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private abbrev C := Cert.cycle
private abbrev D := Cert.split

def gridRow (code : Nat) (p : Fin 9) : Nat :=
  (SendovMasks.maskWord (Fin.ofNat 28 ((code / (32 ^ p.val)) % 32))).toNat

def approved (entry : Nat × Cert) : Bool := verify (gridRow entry.1) [] [] entry.2

private def block0 : List (Nat × Cert) := [
  (24715699851296, (D 857 (C [880,497,240,1005,363,736,857]) (D 862 (C [94,880,497,240,1005,363,862]) (C [94,880,497,240,1005,867,589])))),
  (24784419328032, (D 996 (D 862 (C [94,880,497,996,228,363,862]) (C [94,880,497,996,228,867,589])) (D 862 (C [94,880,497,240,1005,363,862]) (C [94,880,497,240,1005,867,589])))),
  (26983442583584, (D 480 (D 493 (D 862 (D 871 (C [124,749,996,228,363,862,871]) (C [94,880,749,996,228,363,862])) (D 871 (C [124,749,996,228,867,589,871]) (C [94,880,749,996,228,867,589]))) (D 862 (D 871 (C [124,497,996,228,363,862,871]) (C [94,880,497,996,228,363,862])) (D 871 (C [124,497,996,228,867,589,871]) (C [94,880,497,996,228,867,589])))) (D 493 (C [124,749,996,228,363,484,493]) (D 862 (D 871 (C [124,497,996,228,363,862,871]) (C [94,880,497,996,228,363,862])) (D 871 (C [124,497,996,228,867,589,871]) (C [94,880,497,996,228,867,589])))))),
  (24853138804768, (D 996 (C [94,880,497,996,228,867,589]) (D 1001 (C [94,880,1001,737,228,867,589]) (C [94,880,497,240,1005,867,589])))),
  (27052162060320, (D 996 (D 871 (C [124,749,996,228,867,589,871]) (C [94,880,749,996,228,867,589])) (D 871 (C [124,1001,737,228,867,589,871]) (C [94,880,1001,737,228,867,589])))),
  (29251185315872, (D 871 (C [228,867,589,871,376,1001,737]) (D 876 (C [228,867,876,241,376,1001,737]) (C [94,880,1001,737,228,867,589])))),
  (25781925482528, (D 855 (C [121,998,482,855,213,873,364]) (D 860 (C [121,998,860,722,213,873,364]) (C [121,998,482,603,864,873,364])))),
  (25850644959264, (D 998 (D 855 (C [482,855,213,873,364,121,998]) (C [860,722,213,873,364,121,998])) (D 855 (C [109,482,855,213,873,364,1003]) (C [109,860,722,213,873,364,1003])))),
  (28049668214816, (D 351 (D 364 (D 855 (D 873 (C [109,482,855,213,873,364,1003]) (C [109,482,855,878,243,364,1003])) (D 873 (C [109,860,722,213,873,364,1003]) (C [109,860,722,878,243,364,1003]))) (C [374,243,616,1003,109,482,351])) (D 364 (D 855 (D 873 (C [109,482,855,213,873,364,1003]) (C [109,482,855,878,243,364,1003])) (D 873 (C [109,860,722,213,873,364,1003]) (C [109,860,722,878,243,364,1003]))) (D 855 (D 873 (C [616,1003,109,482,855,213,873]) (C [243,616,1003,109,482,855,878])) (D 873 (C [616,1003,109,860,722,213,873]) (C [243,616,1003,109,860,722,878])))))),
  (25919364436000, (D 994 (C [109,860,722,213,873,994,604]) (D 998 (C [860,722,213,873,364,121,998]) (C [109,860,722,213,873,364,1003])))),
  (28118387691552, (D 994 (D 873 (C [109,860,722,213,873,994,604]) (C [109,860,722,878,243,994,604])) (D 873 (C [109,860,722,213,873,616,1003]) (C [109,860,722,878,243,616,1003])))),
  (30317410947104, (D 869 (C [109,860,869,122,495,994,604]) (D 873 (C [109,860,722,213,873,994,604]) (C [109,860,722,878,495,994,604])))),
  (26987737550880, (D 858 (C [124,749,996,858,468,589,871]) (D 862 (C [124,749,996,228,363,862,871]) (C [124,749,996,228,867,589,871])))),
  (27056457027616, (D 996 (D 858 (C [124,749,996,858,468,589,871]) (C [124,749,996,228,867,589,871])) (D 858 (C [124,1001,737,858,468,589,871]) (C [124,1001,737,228,867,589,871])))),
  (29255480283168, (D 107 (D 858 (D 871 (C [107,858,468,589,871,376,1001]) (C [107,858,468,876,241,376,1001])) (D 871 (C [107,228,867,589,871,376,1001]) (C [107,228,867,876,241,376,1001]))) (D 619 (D 120 (C [111,120,241,376,1001,737,228]) (D 858 (D 871 (C [124,1001,737,858,468,589,871]) (C [124,1001,737,858,468,876,241])) (D 871 (C [124,1001,737,228,867,589,871]) (C [124,1001,737,228,867,876,241])))) (C [36,318,628,1001,737,228,111])))),
  (27193895981088, (D 996 (C [858,468,589,871,124,749,996]) (D 1001 (C [107,858,468,589,871,124,1001]) (C [107,858,468,589,871,1006,350]))))
]

private theorem pass0 : block0.all approved = true := by decide +kernel

private def block1 : List (Nat × Cert) := [
  (29392919236640, (D 733 (D 211 (D 720 (D 1001 (D 871 (C [107,858,468,211,871,376,1001]) (C [107,858,468,876,241,376,1001])) (D 871 (C [107,858,468,211,871,1006,350]) (C [107,858,468,876,241,1006,350]))) (C [107,858,468,211,724,733,350])) (C [107,858,216,169,451,733,350])) (D 1001 (D 871 (C [107,858,468,589,871,376,1001]) (C [107,858,468,876,241,376,1001])) (D 871 (C [107,858,468,589,871,1006,350]) (C [107,858,468,876,241,1006,350]))))),
  (28053963182112, (D 855 (C [109,482,855,878,243,616,1003]) (D 860 (C [109,860,722,878,243,616,1003]) (C [243,616,1003,865,349,722,878])))),
  (28122682658848, (D 994 (D 860 (C [109,860,722,878,243,994,604]) (C [243,994,604,865,349,722,878])) (D 860 (C [109,860,722,878,243,616,1003]) (C [243,616,1003,865,349,722,878])))),
  (30321705914400, (D 226 (D 860 (D 869 (C [109,860,869,122,495,994,226]) (C [109,860,722,878,495,994,226])) (D 869 (C [122,495,994,226,865,349,869]) (C [495,994,226,865,349,722,878]))) (D 747 (C [109,230,169,451,747,994,604]) (D 239 (C [109,230,239,122,495,994,604]) (D 860 (D 869 (C [109,860,869,122,243,994,604]) (C [109,860,722,878,243,994,604])) (D 869 (C [122,243,994,604,865,349,869]) (C [243,994,604,865,349,722,878]))))))),
  (28260121612320, (D 994 (C [226,865,349,722,878,243,994]) (D 999 (C [226,865,349,722,878,999,483]) (C [865,349,722,878,243,616,1003])))),
  (30459144867872, (D 604 (D 994 (D 869 (C [122,495,994,226,865,349,869]) (C [495,994,226,865,349,722,878])) (D 869 (C [122,999,483,226,865,349,869]) (C [999,483,226,865,349,722,878]))) (D 92 (D 591 (C [614,483,226,865,349,92,591]) (D 994 (D 869 (C [226,865,349,869,122,495,994]) (C [226,865,349,92,878,495,994])) (D 869 (C [483,226,865,349,869,122,999]) (C [483,226,865,349,92,878,999])))) (C [36,318,614,483,226,865,97])))),
  (29257627766816, (D 858 (C [468,876,241,376,1001,737,858]) (D 863 (C [95,468,876,241,376,1001,863]) (C [876,241,376,1001,737,228,867])))),
  (29395066720288, (D 858 (D 1001 (C [468,876,241,376,1001,107,858]) (C [468,876,241,1006,350,107,858])) (D 1001 (C [95,468,876,241,376,1001,863]) (C [95,468,876,241,1006,350,863])))),
  (29463786197024, (D 997 (C [95,468,876,997,229,602,863]) (D 1001 (C [95,468,876,241,376,1001,863]) (C [95,468,876,241,1006,602,863])))),
  (30323853398048, (D 856 (C [122,495,994,856,214,349,869]) (D 860 (C [109,860,869,122,495,994,604]) (C [122,495,994,604,865,349,869])))),
  (30461292351520, (D 856 (D 994 (C [122,495,994,856,214,349,869]) (C [122,999,483,856,214,349,869])) (D 994 (C [122,495,994,226,865,349,869]) (C [122,999,483,226,865,349,869])))),
  (30530011828256, (D 994 (C [856,214,349,869,122,495,994]) (D 999 (C [735,856,214,349,869,122,999]) (C [110,735,856,214,349,869,1004])))),
  (24718954631200, (D 731 (C [754,497,240,1005,363,862,731]) (D 736 (C [80,754,497,240,1005,363,736]) (C [80,754,497,240,1005,741,575])))),
  (24787674107936, (D 323 (D 736 (D 996 (C [80,754,497,996,228,363,736]) (C [80,754,497,240,1005,363,736])) (D 996 (C [80,754,497,996,228,741,323]) (C [80,754,497,240,1005,741,323]))) (D 875 (D 736 (D 996 (C [754,497,996,228,363,736,80]) (C [754,497,240,1005,363,736,80])) (D 996 (C [754,497,996,228,741,575,80]) (C [754,497,240,1005,741,575,80]))) (C [36,332,754,497,240,879,97])))),
  (26986697363488, (D 493 (D 480 (D 736 (D 745 (C [124,875,996,228,363,736,745]) (C [80,754,875,996,228,363,736])) (D 745 (C [124,875,996,228,741,575,745]) (C [80,754,875,996,228,741,575]))) (C [124,875,996,228,363,484,493])) (D 480 (D 736 (D 745 (C [124,497,996,228,363,736,745]) (C [80,754,497,996,228,363,736])) (D 745 (C [124,497,996,228,741,575,745]) (C [80,754,497,996,228,741,575]))) (D 736 (D 745 (C [124,497,996,228,363,736,745]) (C [80,754,497,996,228,363,736])) (D 745 (C [124,497,996,228,741,575,745]) (C [80,754,497,996,228,741,575])))))),
  (24856393584672, (D 996 (C [80,754,497,996,228,741,575]) (D 1001 (C [80,754,1001,863,228,741,575]) (C [80,754,497,240,1005,741,575]))))
]

private theorem pass1 : block1.all approved = true := by decide +kernel

private def block2 : List (Nat × Cert) := [
  (27055416840224, (D 996 (D 745 (C [124,875,996,228,741,575,745]) (C [80,754,875,996,228,741,575])) (D 745 (C [124,1001,863,228,741,575,745]) (C [80,754,1001,863,228,741,575])))),
  (29254440095776, (D 745 (C [228,741,575,745,376,1001,863]) (D 750 (C [228,741,750,241,376,1001,863]) (C [80,754,1001,863,228,741,575])))),
  (25784140075040, (D 729 (C [121,998,482,729,199,747,364]) (D 734 (C [121,998,734,715,199,747,364]) (C [121,998,482,603,738,747,364])))),
  (25852859551776, (D 998 (D 729 (C [482,729,199,747,364,121,998]) (C [734,715,199,747,364,121,998])) (D 729 (C [109,482,729,199,747,364,1003]) (C [109,734,715,199,747,364,1003])))),
  (28051882807328, (D 364 (D 747 (D 729 (C [109,482,729,199,747,364,1003]) (C [109,734,715,199,747,364,1003])) (D 729 (C [109,482,729,752,243,364,1003]) (C [109,734,715,752,243,364,1003]))) (D 351 (C [374,243,616,1003,109,482,351]) (D 860 (D 747 (D 729 (C [616,1003,109,482,729,199,747]) (C [616,1003,109,734,715,199,747])) (D 729 (C [243,616,1003,109,482,729,752]) (C [243,616,1003,109,734,715,752]))) (C [36,374,243,616,1003,865,97]))))),
  (25921579028512, (D 994 (C [109,734,715,199,747,994,604]) (D 998 (C [734,715,199,747,364,121,998]) (C [109,734,715,199,747,364,1003])))),
  (28120602284064, (D 994 (D 747 (C [109,734,715,199,747,994,604]) (C [109,734,715,752,243,994,604])) (D 747 (C [109,734,715,199,747,616,1003]) (C [109,734,715,752,243,616,1003])))),
  (30319625539616, (D 743 (C [109,734,743,122,495,994,604]) (D 747 (C [109,734,715,199,747,994,604]) (C [109,734,715,752,495,994,604])))),
  (26987871768608, (D 858 (C [124,749,996,858,468,589,871]) (D 862 (C [124,749,996,228,363,862,871]) (C [124,749,996,228,867,589,871])))),
  (27056591245344, (D 996 (D 858 (C [124,749,996,858,468,589,871]) (C [124,749,996,228,867,589,871])) (D 858 (C [124,1001,737,858,468,589,871]) (C [124,1001,737,228,867,589,871])))),
  (29255614500896, (D 107 (D 858 (D 871 (C [107,858,468,589,871,376,1001]) (C [107,858,468,876,241,376,1001])) (D 871 (C [107,228,867,589,871,376,1001]) (C [107,228,867,876,241,376,1001]))) (D 120 (C [120,241,376,1001,737,228,111]) (D 619 (D 858 (D 871 (C [124,1001,737,858,468,589,871]) (C [124,1001,737,858,468,876,241])) (D 871 (C [124,1001,737,228,867,589,871]) (C [124,1001,737,228,867,876,241]))) (C [36,318,628,1001,737,228,111]))))),
  (27194030198816, (D 996 (C [858,468,589,871,124,749,996]) (D 1001 (C [107,858,468,589,871,124,1001]) (C [107,858,468,589,871,1006,350])))),
  (29393053454368, (D 1001 (D 871 (C [107,858,468,589,871,376,1001]) (C [107,858,468,876,241,376,1001])) (D 871 (C [107,858,468,589,871,1006,350]) (C [107,858,468,876,241,1006,350])))),
  (28054097399840, (D 855 (C [109,482,855,878,243,616,1003]) (D 860 (C [109,860,722,878,243,616,1003]) (C [243,616,1003,865,349,722,878])))),
  (28122816876576, (D 994 (D 860 (C [109,860,722,878,243,994,604]) (C [243,994,604,865,349,722,878])) (D 860 (C [109,860,722,878,243,616,1003]) (C [243,616,1003,865,349,722,878])))),
  (30321840132128, (D 226 (D 239 (D 860 (D 869 (C [109,860,869,122,495,994,226]) (C [109,860,722,878,495,994,226])) (D 869 (C [122,495,994,226,865,349,869]) (C [495,994,226,865,349,722,878]))) (D 860 (D 869 (C [109,860,869,122,243,994,226]) (C [109,860,722,878,243,994,226])) (D 869 (C [122,243,994,226,865,349,869]) (C [243,994,226,865,349,722,878])))) (D 239 (C [109,230,239,122,495,994,604]) (D 860 (D 869 (C [109,860,869,122,243,994,604]) (C [109,860,722,878,243,994,604])) (D 869 (C [122,243,994,604,865,349,869]) (C [243,994,604,865,349,722,878]))))))
]

private theorem pass2 : block2.all approved = true := by decide +kernel

private def block3 : List (Nat × Cert) := [
  (28260255830048, (D 994 (C [226,865,349,722,878,243,994]) (D 999 (C [226,865,349,722,878,999,483]) (C [865,349,722,878,243,616,1003])))),
  (30459279085600, (D 92 (D 869 (D 994 (C [122,495,994,226,865,349,869]) (C [122,999,483,226,865,349,869])) (D 994 (C [92,878,495,994,226,865,349]) (C [92,878,999,483,226,865,349]))) (D 604 (D 869 (D 994 (C [97,869,122,495,994,226,865]) (C [97,869,122,999,483,226,865])) (D 994 (C [97,722,878,495,994,226,865]) (C [97,722,878,999,483,226,865]))) (C [36,318,614,483,226,865,97])))),
  (29257761984544, (D 858 (C [468,876,241,376,1001,737,858]) (D 863 (C [95,468,876,241,376,1001,863]) (C [876,241,376,1001,737,228,867])))),
  (29395200938016, (D 858 (D 1001 (C [468,876,241,376,1001,107,858]) (C [468,876,241,1006,350,107,858])) (D 1001 (C [95,468,876,241,376,1001,863]) (C [95,468,876,241,1006,350,863])))),
  (29463920414752, (D 997 (C [95,468,876,997,229,602,863]) (D 1001 (C [95,468,876,241,376,1001,863]) (C [95,468,876,241,1006,602,863])))),
  (30323987615776, (D 856 (C [122,495,994,856,214,349,869]) (D 860 (C [109,860,869,122,495,994,604]) (C [122,495,994,604,865,349,869])))),
  (30461426569248, (D 856 (D 994 (C [122,495,994,856,214,349,869]) (C [122,999,483,856,214,349,869])) (D 994 (C [122,495,994,226,865,349,869]) (C [122,999,483,226,865,349,869])))),
  (30530146045984, (D 994 (C [856,214,349,869,122,495,994]) (D 999 (C [735,856,214,349,869,122,999]) (C [110,735,856,214,349,869,1004])))),
  (24717881937952, (D 731 (C [754,497,240,1005,363,610,731]) (D 736 (C [80,754,497,240,1005,363,736]) (C [80,754,497,240,1005,741,722])))),
  (24786601414688, (D 996 (D 736 (C [80,754,497,996,228,363,736]) (C [80,754,497,996,228,741,722])) (D 736 (C [80,754,497,240,1005,363,736]) (C [80,754,497,240,1005,741,722])))),
  (26985624670240, (D 493 (D 480 (D 858 (C [124,623,996,858,216,169,493]) (D 745 (D 736 (C [124,623,996,228,363,736,745]) (C [124,623,996,228,741,722,745])) (D 736 (C [80,754,623,996,228,363,736]) (C [80,754,623,996,228,741,722])))) (C [124,623,996,228,363,484,493])) (D 745 (D 736 (C [124,497,996,228,363,736,745]) (C [124,497,996,228,741,722,745])) (D 736 (C [80,754,497,996,228,363,736]) (C [80,754,497,996,228,741,722]))))),
  (24855320891424, (D 996 (C [80,754,497,996,228,741,722]) (D 1001 (C [80,754,1001,611,228,741,722]) (C [80,754,497,240,1005,741,722])))),
  (27054344146976, (D 996 (D 745 (C [124,623,996,228,741,722,745]) (C [80,754,623,996,228,741,722])) (D 745 (C [124,1001,611,228,741,722,745]) (C [80,754,1001,611,228,741,722])))),
  (29253367402528, (D 745 (C [228,741,722,745,376,1001,611]) (D 750 (C [228,741,750,241,376,1001,611]) (C [80,754,1001,611,228,741,722])))),
  (25783067381792, (D 729 (C [121,998,482,729,199,747,364]) (D 734 (C [121,998,734,582,199,747,364]) (C [121,998,482,855,738,747,364])))),
  (25851786858528, (D 451 (D 868 (D 729 (D 998 (C [482,729,199,747,364,121,998]) (C [109,482,729,199,747,364,1003])) (D 998 (C [734,582,199,747,364,121,998]) (C [109,734,582,199,747,364,1003]))) (C [121,872,216,169,451,747,364])) (D 729 (D 998 (C [482,729,199,747,364,121,998]) (C [109,482,729,199,747,364,1003])) (D 998 (C [734,456,199,747,364,121,998]) (C [109,734,456,199,747,364,1003])))))
]

private theorem pass3 : block3.all approved = true := by decide +kernel

private def block4 : List (Nat × Cert) := [
  (28050810114080, (D 364 (D 351 (D 729 (D 747 (C [109,482,729,199,747,364,1003]) (C [109,482,729,752,243,364,1003])) (D 747 (C [109,734,582,199,747,364,1003]) (C [109,734,582,752,243,364,1003]))) (D 729 (D 747 (C [109,482,729,199,747,364,1003]) (C [109,482,729,752,243,364,1003])) (D 747 (C [109,734,582,199,747,364,1003]) (C [109,734,582,752,243,364,1003])))) (D 351 (C [374,243,868,1003,109,482,351]) (D 729 (D 747 (C [868,1003,109,482,729,199,747]) (C [243,868,1003,109,482,729,752])) (D 747 (C [868,1003,109,734,582,199,747]) (C [243,868,1003,109,734,582,752])))))),
  (25920506335264, (D 994 (C [109,734,582,199,747,994,856]) (D 998 (C [734,582,199,747,364,121,998]) (C [109,734,582,199,747,364,1003])))),
  (28119529590816, (D 994 (D 747 (C [109,734,582,199,747,994,856]) (C [109,734,582,752,243,994,856])) (D 747 (C [109,734,582,199,747,868,1003]) (C [109,734,582,752,243,868,1003])))),
  (30318552846368, (D 743 (C [109,734,743,122,495,994,856]) (D 747 (C [109,734,582,199,747,994,856]) (C [109,734,582,752,495,994,856])))),
  (26987839262752, (D 858 (C [124,623,996,858,468,715,871]) (D 862 (C [124,623,996,228,363,862,871]) (C [124,623,996,228,867,715,871])))),
  (27056558739488, (D 996 (D 858 (C [124,623,996,858,468,715,871]) (C [124,623,996,228,867,715,871])) (D 858 (C [124,1001,611,858,468,715,871]) (C [124,1001,611,228,867,715,871])))),
  (29255581995040, (D 107 (D 120 (D 858 (D 871 (C [107,858,468,715,871,376,1001]) (C [107,858,468,876,241,376,1001])) (D 871 (C [107,228,867,715,871,376,1001]) (C [107,228,867,876,241,376,1001]))) (D 858 (D 871 (C [107,858,468,715,871,124,1001]) (C [107,858,468,876,241,124,1001])) (D 871 (C [107,228,867,715,871,124,1001]) (C [107,228,867,876,241,124,1001])))) (D 120 (C [111,120,241,376,1001,611,228]) (D 858 (D 871 (C [124,1001,611,858,468,715,871]) (C [124,1001,611,858,468,876,241])) (D 871 (C [124,1001,611,228,867,715,871]) (C [124,1001,611,228,867,876,241])))))),
  (27193997692960, (D 996 (C [858,468,715,871,124,623,996]) (D 1001 (C [107,858,468,715,871,124,1001]) (C [107,858,468,715,871,1006,350])))),
  (29393020948512, (D 211 (D 871 (D 1001 (C [107,858,468,211,871,376,1001]) (C [107,858,468,211,871,1006,350])) (D 1001 (C [107,858,468,876,241,376,1001]) (C [107,858,468,876,241,1006,350]))) (D 607 (C [107,858,216,169,437,607,350]) (D 871 (D 1001 (C [107,858,216,715,871,376,1001]) (C [107,858,216,715,871,1006,350])) (D 1001 (C [107,858,216,876,241,376,1001]) (C [107,858,216,876,241,1006,350])))))),
  (28054064893984, (D 855 (C [109,482,855,878,243,742,1003]) (D 860 (C [109,860,596,878,243,742,1003]) (C [243,742,1003,865,349,596,878])))),
  (28122784370720, (D 994 (D 860 (C [109,860,596,878,243,994,730]) (C [243,994,730,865,349,596,878])) (D 860 (C [109,860,596,878,243,742,1003]) (C [243,742,1003,865,349,596,878])))),
  (30321807626272, (D 226 (D 860 (D 869 (C [109,860,869,122,495,994,226]) (C [109,860,596,878,495,994,226])) (D 869 (C [122,495,994,226,865,349,869]) (C [495,994,226,865,349,596,878]))) (D 239 (C [109,230,239,122,495,994,730]) (D 621 (C [109,230,169,437,621,994,730]) (D 860 (D 869 (C [109,860,869,122,243,994,730]) (C [109,860,596,878,243,994,730])) (D 869 (C [122,243,994,730,865,349,869]) (C [243,994,730,865,349,596,878]))))))),
  (28260223324192, (D 994 (C [226,865,349,596,878,243,994]) (D 999 (C [226,865,349,596,878,999,483]) (C [865,349,596,878,243,742,1003])))),
  (30459246579744, (D 994 (D 869 (C [122,495,994,226,865,349,869]) (C [495,994,226,865,349,596,878])) (D 869 (C [122,999,483,226,865,349,869]) (C [999,483,226,865,349,596,878])))),
  (29257729478688, (D 858 (C [468,876,241,376,1001,611,858]) (D 863 (C [95,468,876,241,376,1001,863]) (C [876,241,376,1001,611,228,867])))),
  (29395168432160, (D 858 (D 1001 (C [468,876,241,376,1001,107,858]) (C [468,876,241,1006,350,107,858])) (D 1001 (C [95,468,876,241,376,1001,863]) (C [95,468,876,241,1006,350,863]))))
]

private theorem pass4 : block4.all approved = true := by decide +kernel

private def block5 : List (Nat × Cert) := [
  (29463887908896, (D 997 (C [95,468,876,997,229,728,863]) (D 1001 (C [95,468,876,241,376,1001,863]) (C [95,468,876,241,1006,728,863])))),
  (30323955109920, (D 856 (C [122,495,994,856,214,349,869]) (D 860 (C [109,860,869,122,495,994,730]) (C [122,495,994,730,865,349,869])))),
  (30461394063392, (D 856 (D 994 (C [122,495,994,856,214,349,869]) (C [122,999,483,856,214,349,869])) (D 994 (C [122,495,994,226,865,349,869]) (C [122,999,483,226,865,349,869])))),
  (30530113540128, (D 994 (C [856,214,349,869,122,495,994]) (D 999 (C [609,856,214,349,869,122,999]) (C [110,609,856,214,349,869,1004])))),
  (24719023837216, (D 605 (C [628,497,240,1005,363,862,605]) (D 610 (C [66,628,497,240,1005,363,610]) (C [66,628,497,240,1005,615,582])))),
  (24787743313952, (D 875 (D 996 (D 610 (C [66,628,497,996,228,363,610]) (C [66,628,497,996,228,615,582])) (D 610 (C [66,628,497,240,1005,363,610]) (C [66,628,497,240,1005,615,582]))) (D 309 (D 591 (D 996 (D 610 (C [66,628,497,996,228,363,610]) (C [66,628,497,996,228,615,309])) (D 610 (C [66,628,497,240,1005,363,610]) (C [66,628,497,240,1005,615,309]))) (C [66,628,497,240,879,601,309])) (C [36,318,628,497,240,879,97])))),
  (26986766569504, (D 493 (D 732 (C [124,875,996,732,202,169,493]) (D 480 (D 619 (D 610 (C [124,875,996,228,363,610,619]) (C [124,875,996,228,615,582,619])) (D 610 (C [66,628,875,996,228,363,610]) (C [66,628,875,996,228,615,582]))) (C [124,875,996,228,363,484,493]))) (D 619 (D 610 (C [124,497,996,228,363,610,619]) (C [124,497,996,228,615,582,619])) (D 610 (C [66,628,497,996,228,363,610]) (C [66,628,497,996,228,615,582]))))),
  (24856462790688, (D 996 (C [66,628,497,996,228,615,582]) (D 1001 (C [66,628,1001,863,228,615,582]) (C [66,628,497,240,1005,615,582])))),
  (27055486046240, (D 996 (D 619 (C [124,875,996,228,615,582,619]) (C [66,628,875,996,228,615,582])) (D 619 (C [124,1001,863,228,615,582,619]) (C [66,628,1001,863,228,615,582])))),
  (29254509301792, (D 619 (C [228,615,582,619,376,1001,863]) (D 624 (C [228,615,624,241,376,1001,863]) (C [66,628,1001,863,228,615,582])))),
  (25784176775200, (D 603 (C [121,998,482,603,185,621,364]) (D 608 (C [121,998,608,589,185,621,364]) (C [121,998,482,729,612,621,364])))),
  (25852896251936, (D 742 (D 998 (D 603 (C [482,603,185,621,364,121,998]) (C [608,589,185,621,364,121,998])) (D 603 (C [109,482,603,185,621,364,1003]) (C [109,608,589,185,621,364,1003]))) (D 437 (C [121,746,202,169,437,621,364]) (D 580 (C [121,746,580,442,185,621,364]) (D 998 (D 603 (C [482,603,185,621,364,121,998]) (C [608,442,185,621,364,121,998])) (D 603 (C [109,482,603,185,621,364,1003]) (C [109,608,442,185,621,364,1003]))))))),
  (28051919507488, (D 364 (D 621 (D 603 (C [109,482,603,185,621,364,1003]) (C [109,608,589,185,621,364,1003])) (D 603 (C [109,482,603,626,243,364,1003]) (C [109,608,589,626,243,364,1003]))) (D 860 (D 351 (C [374,243,742,1003,109,482,351]) (D 621 (D 603 (C [742,1003,109,482,603,185,621]) (C [742,1003,109,608,589,185,621])) (D 603 (C [243,742,1003,109,482,603,626]) (C [243,742,1003,109,608,589,626])))) (C [36,374,243,742,1003,865,97])))),
  (25921615728672, (D 994 (C [109,608,589,185,621,994,730]) (D 998 (C [608,589,185,621,364,121,998]) (C [109,608,589,185,621,364,1003])))),
  (28120638984224, (D 994 (D 621 (C [109,608,589,185,621,994,730]) (C [109,608,589,626,243,994,730])) (D 621 (C [109,608,589,185,621,742,1003]) (C [109,608,589,626,243,742,1003])))),
  (30319662239776, (D 617 (C [109,608,617,122,495,994,730]) (D 621 (C [109,608,589,185,621,994,730]) (C [109,608,589,626,495,994,730]))))
]

private theorem pass5 : block5.all approved = true := by decide +kernel

private def block6 : List (Nat × Cert) := [
  (26987875962912, (D 858 (C [124,749,996,858,468,589,871]) (D 862 (C [124,749,996,228,363,862,871]) (C [124,749,996,228,867,589,871])))),
  (27056595439648, (D 996 (D 858 (C [124,749,996,858,468,589,871]) (C [124,749,996,228,867,589,871])) (D 858 (C [124,1001,737,858,468,589,871]) (C [124,1001,737,228,867,589,871])))),
  (29255618695200, (D 107 (D 120 (D 858 (D 871 (C [376,1001,107,858,468,589,871]) (C [241,376,1001,107,858,468,876])) (D 871 (C [376,1001,107,228,867,589,871]) (C [241,376,1001,107,228,867,876]))) (D 858 (D 871 (C [107,858,468,589,871,124,1001]) (C [107,858,468,876,241,124,1001])) (D 871 (C [107,228,867,589,871,124,1001]) (C [107,228,867,876,241,124,1001])))) (D 120 (C [120,241,376,1001,737,228,111]) (D 858 (D 871 (C [124,1001,737,858,468,589,871]) (C [124,1001,737,858,468,876,241])) (D 871 (C [124,1001,737,228,867,589,871]) (C [124,1001,737,228,867,876,241])))))),
  (27194034393120, (D 996 (C [858,468,589,871,124,749,996]) (D 1001 (C [107,858,468,589,871,124,1001]) (C [107,858,468,589,871,1006,350])))),
  (29393057648672, (D 1001 (D 871 (C [107,858,468,589,871,376,1001]) (C [107,858,468,876,241,376,1001])) (D 871 (C [107,858,468,589,871,1006,350]) (C [107,858,468,876,241,1006,350])))),
  (28054101594144, (D 855 (C [109,482,855,878,243,616,1003]) (D 860 (C [109,860,722,878,243,616,1003]) (C [243,616,1003,865,349,722,878])))),
  (28122821070880, (D 994 (D 860 (C [109,860,722,878,243,994,604]) (C [243,994,604,865,349,722,878])) (D 860 (C [109,860,722,878,243,616,1003]) (C [243,616,1003,865,349,722,878])))),
  (30321844326432, (D 226 (D 239 (D 860 (D 869 (C [109,860,869,122,495,994,226]) (C [109,860,722,878,495,994,226])) (D 869 (C [122,495,994,226,865,349,869]) (C [495,994,226,865,349,722,878]))) (D 860 (D 869 (C [109,860,869,122,243,994,226]) (C [109,860,722,878,243,994,226])) (D 869 (C [122,243,994,226,865,349,869]) (C [243,994,226,865,349,722,878])))) (D 239 (C [109,230,239,122,495,994,604]) (D 860 (D 869 (C [109,860,869,122,243,994,604]) (C [109,860,722,878,243,994,604])) (D 869 (C [122,243,994,604,865,349,869]) (C [243,994,604,865,349,722,878])))))),
  (28260260024352, (D 994 (C [226,865,349,722,878,243,994]) (D 999 (C [226,865,349,722,878,999,483]) (C [865,349,722,878,243,616,1003])))),
  (30459283279904, (D 994 (D 869 (C [122,495,994,226,865,349,869]) (C [495,994,226,865,349,722,878])) (D 869 (C [122,999,483,226,865,349,869]) (C [999,483,226,865,349,722,878])))),
  (29257766178848, (D 858 (C [468,876,241,376,1001,737,858]) (D 863 (C [95,468,876,241,376,1001,863]) (C [876,241,376,1001,737,228,867])))),
  (29395205132320, (D 1001 (D 858 (C [468,876,241,376,1001,107,858]) (C [95,468,876,241,376,1001,863])) (D 858 (C [468,876,241,1006,350,107,858]) (C [95,468,876,241,1006,350,863])))),
  (29463924609056, (D 997 (C [95,468,876,997,229,602,863]) (D 1001 (C [95,468,876,241,376,1001,863]) (C [95,468,876,241,1006,602,863])))),
  (30323991810080, (D 856 (C [122,495,994,856,214,349,869]) (D 860 (C [109,860,869,122,495,994,604]) (C [122,495,994,604,865,349,869])))),
  (30461430763552, (D 994 (D 856 (C [122,495,994,856,214,349,869]) (C [122,495,994,226,865,349,869])) (D 856 (C [122,999,483,856,214,349,869]) (C [122,999,483,226,865,349,869])))),
  (30530150240288, (D 994 (C [856,214,349,869,122,495,994]) (D 999 (C [735,856,214,349,869,122,999]) (C [110,735,856,214,349,869,1004]))))
]

private theorem pass6 : block6.all approved = true := by decide +kernel

private def block7 : List (Nat × Cert) := [
  (24718954696736, (D 731 (C [754,497,240,1005,363,862,731]) (D 736 (C [80,754,497,240,1005,363,736]) (C [80,754,497,240,1005,741,575])))),
  (24787674173472, (D 323 (D 736 (D 996 (C [80,754,497,996,228,363,736]) (C [80,754,497,240,1005,363,736])) (D 996 (C [80,754,497,996,228,741,323]) (C [80,754,497,240,1005,741,323]))) (D 875 (D 736 (D 996 (C [754,497,996,228,363,736,80]) (C [754,497,240,1005,363,736,80])) (D 996 (C [754,497,996,228,741,575,80]) (C [754,497,240,1005,741,575,80]))) (C [36,332,754,497,240,879,97])))),
  (26986697429024, (D 745 (D 736 (C [124,497,996,228,363,736,745]) (C [124,497,996,228,741,575,745])) (D 736 (C [80,754,497,996,228,363,736]) (C [80,754,497,996,228,741,575])))),
  (24856393650208, (D 996 (C [80,754,497,996,228,741,575]) (D 1001 (C [80,754,1001,863,228,741,575]) (C [80,754,497,240,1005,741,575])))),
  (27055416905760, (D 745 (D 996 (C [124,497,996,228,741,575,745]) (C [124,1001,863,228,741,575,745])) (D 996 (C [80,754,497,996,228,741,575]) (C [80,754,1001,863,228,741,575])))),
  (29254440161312, (D 745 (C [228,741,575,745,376,1001,863]) (D 750 (C [228,741,750,241,376,1001,863]) (C [80,754,1001,863,228,741,575])))),
  (25784140140576, (D 729 (C [121,998,482,729,199,747,364]) (D 734 (C [121,998,734,456,199,747,364]) (C [121,998,482,603,738,747,364])))),
  (25852859617312, (D 998 (D 729 (C [482,729,199,747,364,121,998]) (C [734,456,199,747,364,121,998])) (D 729 (C [109,482,729,199,747,364,1003]) (C [109,734,456,199,747,364,1003])))),
  (28051882872864, (D 729 (D 747 (C [109,482,729,199,747,616,1003]) (C [109,482,729,752,243,616,1003])) (D 747 (C [109,734,456,199,747,616,1003]) (C [109,734,456,752,243,616,1003])))),
  (25921579094048, (D 994 (C [109,734,456,199,747,994,604]) (D 998 (C [734,456,199,747,364,121,998]) (C [109,734,456,199,747,364,1003])))),
  (28120602349600, (D 747 (D 994 (C [109,734,456,199,747,994,604]) (C [109,734,456,199,747,616,1003])) (D 994 (C [109,734,456,752,243,994,604]) (C [109,734,456,752,243,616,1003])))),
  (30319625605152, (D 743 (C [109,734,743,122,495,994,604]) (D 747 (C [109,734,456,199,747,994,604]) (C [109,734,456,752,495,994,604])))),
  (26987871834144, (D 858 (C [124,497,996,858,468,589,871]) (D 862 (C [124,497,996,228,363,862,871]) (C [124,497,996,228,867,589,871])))),
  (27056591310880, (D 996 (D 858 (C [124,497,996,858,468,589,871]) (C [124,497,996,228,867,589,871])) (D 858 (C [124,1001,737,858,468,589,871]) (C [124,1001,737,228,867,589,871])))),
  (29255614566432, (D 107 (D 120 (D 480 (D 619 (D 858 (D 871 (C [376,1001,107,858,468,589,871]) (C [241,376,1001,107,858,468,876])) (D 871 (C [376,1001,107,228,867,589,871]) (C [241,376,1001,107,228,867,876]))) (D 858 (D 871 (C [1001,107,858,468,589,871,376]) (C [1001,107,858,468,876,241,376])) (D 871 (C [1001,107,228,867,589,871,376]) (C [1001,107,228,867,876,241,376])))) (C [83,120,241,376,1001,485,452])) (D 480 (D 619 (D 858 (D 871 (C [107,858,468,589,871,124,1001]) (C [107,858,468,876,241,124,1001])) (D 871 (C [107,228,867,589,871,124,1001]) (C [107,228,867,876,241,124,1001]))) (D 858 (D 871 (C [1001,107,858,468,589,871,124]) (C [1001,107,858,468,876,241,124])) (D 871 (C [1001,107,228,867,589,871,124]) (C [1001,107,228,867,876,241,124])))) (D 619 (D 858 (D 871 (C [107,858,468,589,871,124,1001]) (C [107,858,468,876,241,124,1001])) (D 871 (C [107,228,867,589,871,124,1001]) (C [107,228,867,876,241,124,1001]))) (C [36,318,628,1001,485,452,83])))) (D 120 (C [120,241,376,1001,737,228,111]) (D 619 (D 480 (D 858 (D 871 (C [124,1001,737,858,468,589,871]) (C [124,1001,737,858,468,876,241])) (D 871 (C [124,1001,737,228,867,589,871]) (C [124,1001,737,228,867,876,241]))) (D 858 (D 871 (C [124,1001,485,858,468,589,871]) (C [124,1001,485,858,468,876,241])) (D 871 (C [124,1001,485,228,867,589,871]) (C [124,1001,485,228,867,876,241])))) (C [36,318,628,1001,737,228,111]))))),
  (27194030264352, (D 996 (C [858,468,589,871,124,497,996]) (D 1001 (C [107,858,468,589,871,124,1001]) (C [107,858,468,589,871,1006,350]))))
]

private theorem pass7 : block7.all approved = true := by decide +kernel

private def block8 : List (Nat × Cert) := [
  (29393053519904, (D 1001 (D 871 (C [107,858,468,589,871,376,1001]) (C [107,858,468,876,241,376,1001])) (D 871 (C [107,858,468,589,871,1006,350]) (C [107,858,468,876,241,1006,350])))),
  (28054097465376, (D 855 (C [109,482,855,878,243,616,1003]) (D 860 (C [109,860,722,878,243,616,1003]) (C [243,616,1003,865,349,722,878])))),
  (28122816942112, (D 92 (D 495 (D 860 (D 994 (C [92,878,243,994,604,109,860]) (C [92,878,243,616,1003,109,860])) (D 994 (C [92,878,243,994,604,865,349]) (C [92,878,243,616,1003,865,349]))) (C [83,92,878,243,616,499,452])) (D 860 (D 994 (C [722,878,243,994,604,109,860]) (C [722,878,243,616,1003,109,860])) (D 994 (C [97,722,878,243,994,604,865]) (C [97,722,878,243,616,1003,865]))))),
  (30321840197664, (D 226 (D 239 (D 860 (D 869 (C [109,860,869,122,495,994,226]) (C [109,860,722,878,495,994,226])) (D 869 (C [122,495,994,226,865,349,869]) (C [495,994,226,865,349,722,878]))) (D 860 (D 869 (C [109,860,869,122,243,994,226]) (C [109,860,722,878,243,994,226])) (D 869 (C [122,243,994,226,865,349,869]) (C [243,994,226,865,349,722,878])))) (D 239 (C [109,230,239,122,495,994,604]) (D 860 (D 869 (C [109,860,869,122,243,994,604]) (C [109,860,722,878,243,994,604])) (D 869 (C [122,243,994,604,865,349,869]) (C [243,994,604,865,349,722,878])))))),
  (28260255895584, (D 994 (C [226,865,349,722,878,243,994]) (D 999 (C [226,865,349,722,878,999,483]) (C [865,349,722,878,243,616,1003])))),
  (30459279151136, (D 92 (D 869 (D 994 (C [122,495,994,226,865,349,869]) (C [122,999,483,226,865,349,869])) (D 994 (C [92,878,495,994,226,865,349]) (C [92,878,999,483,226,865,349]))) (D 604 (D 869 (D 994 (C [97,869,122,495,994,226,865]) (C [97,869,122,999,483,226,865])) (D 994 (C [97,722,878,495,994,226,865]) (C [97,722,878,999,483,226,865]))) (C [36,318,614,483,226,865,97])))),
  (29257762050080, (D 858 (C [468,876,241,376,1001,737,858]) (D 863 (C [95,468,876,241,376,1001,863]) (C [876,241,376,1001,737,228,867])))),
  (29395201003552, (D 858 (D 1001 (C [468,876,241,376,1001,107,858]) (C [468,876,241,1006,350,107,858])) (D 1001 (C [95,468,876,241,376,1001,863]) (C [95,468,876,241,1006,350,863])))),
  (29463920480288, (D 997 (C [95,468,876,997,229,602,863]) (D 1001 (C [95,468,876,241,376,1001,863]) (C [95,468,876,241,1006,602,863])))),
  (30323987681312, (D 856 (C [122,495,994,856,214,349,869]) (D 860 (C [109,860,869,122,495,994,604]) (C [122,495,994,604,865,349,869])))),
  (30461426634784, (D 856 (D 994 (C [122,495,994,856,214,349,869]) (C [122,999,483,856,214,349,869])) (D 994 (C [122,495,994,226,865,349,869]) (C [122,999,483,226,865,349,869])))),
  (30530146111520, (D 994 (C [856,214,349,869,122,495,994]) (D 999 (C [483,856,214,349,869,122,999]) (C [110,483,856,214,349,869,1004])))),
  (24719023902752, (D 605 (C [628,497,240,1005,363,862,605]) (D 610 (C [66,628,497,240,1005,363,610]) (C [66,628,497,240,1005,615,582])))),
  (24787743379488, (D 875 (D 996 (D 610 (C [66,628,497,996,228,363,610]) (C [66,628,497,996,228,615,582])) (D 610 (C [66,628,497,240,1005,363,610]) (C [66,628,497,240,1005,615,582]))) (D 309 (D 591 (D 996 (D 610 (C [66,628,497,996,228,363,610]) (C [66,628,497,996,228,615,309])) (D 610 (C [66,628,497,240,1005,363,610]) (C [66,628,497,240,1005,615,309]))) (C [66,628,497,240,879,601,309])) (C [36,318,628,497,240,879,97])))),
  (26986766635040, (D 619 (D 610 (C [124,497,996,228,363,610,619]) (C [124,497,996,228,615,582,619])) (D 610 (C [66,628,497,996,228,363,610]) (C [66,628,497,996,228,615,582])))),
  (24856462856224, (D 996 (C [66,628,497,996,228,615,582]) (D 1001 (C [66,628,1001,863,228,615,582]) (C [66,628,497,240,1005,615,582]))))
]

private theorem pass8 : block8.all approved = true := by decide +kernel

private def block9 : List (Nat × Cert) := [
  (27055486111776, (D 619 (D 996 (C [124,497,996,228,615,582,619]) (C [124,1001,863,228,615,582,619])) (D 996 (C [66,628,497,996,228,615,582]) (C [66,628,1001,863,228,615,582])))),
  (29254509367328, (D 619 (C [228,615,582,619,376,1001,863]) (D 624 (C [228,615,624,241,376,1001,863]) (C [66,628,1001,863,228,615,582])))),
  (25784176840736, (D 603 (C [121,998,482,603,185,621,364]) (D 608 (C [121,998,608,442,185,621,364]) (C [121,998,482,729,612,621,364])))),
  (25852896317472, (D 742 (D 580 (D 603 (D 998 (C [482,603,185,621,364,121,998]) (C [109,482,603,185,621,364,1003])) (D 998 (C [608,442,185,621,364,121,998]) (C [109,608,442,185,621,364,1003]))) (D 603 (D 998 (C [482,603,185,621,364,121,998]) (C [109,482,603,185,621,364,1003])) (D 998 (C [608,442,185,621,364,121,998]) (C [109,608,442,185,621,364,1003])))) (D 580 (C [121,746,580,442,185,621,364]) (D 603 (D 998 (C [482,603,185,621,364,121,998]) (C [109,482,603,185,621,364,1003])) (D 998 (C [608,442,185,621,364,121,998]) (C [109,608,442,185,621,364,1003])))))),
  (28051919573024, (D 603 (D 621 (C [109,482,603,185,621,742,1003]) (C [109,482,603,626,243,742,1003])) (D 621 (C [109,608,442,185,621,742,1003]) (C [109,608,442,626,243,742,1003])))),
  (25921615794208, (D 994 (C [109,608,442,185,621,994,730]) (D 998 (C [608,442,185,621,364,121,998]) (C [109,608,442,185,621,364,1003])))),
  (28120639049760, (D 621 (D 994 (C [109,608,442,185,621,994,730]) (C [109,608,442,185,621,742,1003])) (D 994 (C [109,608,442,626,243,994,730]) (C [109,608,442,626,243,742,1003])))),
  (30319662305312, (D 617 (C [109,608,617,122,495,994,730]) (D 621 (C [109,608,442,185,621,994,730]) (C [109,608,442,626,495,994,730])))),
  (26987876028448, (D 858 (C [124,497,996,858,468,589,871]) (D 862 (C [124,497,996,228,363,862,871]) (C [124,497,996,228,867,589,871])))),
  (27056595505184, (D 996 (D 858 (C [124,497,996,858,468,589,871]) (C [124,497,996,228,867,589,871])) (D 858 (C [124,1001,737,858,468,589,871]) (C [124,1001,737,228,867,589,871])))),
  (29255618760736, (D 120 (D 107 (D 480 (D 871 (D 858 (C [376,1001,107,858,468,589,871]) (C [376,1001,107,228,867,589,871])) (D 858 (C [241,376,1001,107,858,468,876]) (C [241,376,1001,107,228,867,876]))) (C [83,120,241,376,1001,485,452])) (C [120,241,376,1001,737,228,111])) (D 871 (D 858 (C [124,1001,737,858,468,589,871]) (C [124,1001,737,228,867,589,871])) (D 858 (C [124,1001,737,858,468,876,241]) (C [124,1001,737,228,867,876,241]))))),
  (27194034458656, (D 996 (C [858,468,589,871,124,497,996]) (D 1001 (C [107,858,468,589,871,124,1001]) (C [107,858,468,589,871,1006,350])))),
  (29393057714208, (D 1001 (D 871 (C [107,858,468,589,871,376,1001]) (C [107,858,468,876,241,376,1001])) (D 871 (C [107,858,468,589,871,1006,350]) (C [107,858,468,876,241,1006,350])))),
  (28054101659680, (D 855 (C [109,482,855,878,243,616,1003]) (D 860 (C [109,860,722,878,243,616,1003]) (C [243,616,1003,865,349,722,878])))),
  (28122821136416, (D 92 (D 495 (D 860 (D 994 (C [92,878,243,994,604,109,860]) (C [92,878,243,616,1003,109,860])) (D 994 (C [92,878,243,994,604,865,349]) (C [92,878,243,616,1003,865,349]))) (C [83,92,878,243,616,499,452])) (D 860 (D 994 (C [722,878,243,994,604,109,860]) (C [722,878,243,616,1003,109,860])) (D 994 (C [97,722,878,243,994,604,865]) (C [97,722,878,243,616,1003,865]))))),
  (30321844391968, (D 239 (D 226 (D 860 (D 869 (C [109,860,869,122,495,994,226]) (C [109,860,722,878,495,994,226])) (D 869 (C [122,495,994,226,865,349,869]) (C [495,994,226,865,349,722,878]))) (C [109,230,239,122,495,994,604])) (D 226 (D 860 (D 869 (C [109,860,869,122,243,994,226]) (C [109,860,722,878,243,994,226])) (D 869 (C [122,243,994,226,865,349,869]) (C [243,994,226,865,349,722,878]))) (D 860 (D 869 (C [109,860,869,122,243,994,604]) (C [109,860,722,878,243,994,604])) (D 869 (C [122,243,994,604,865,349,869]) (C [243,994,604,865,349,722,878]))))))
]

private theorem pass9 : block9.all approved = true := by decide +kernel

private def block10 : List (Nat × Cert) := [
  (28260260089888, (D 994 (C [226,865,349,722,878,243,994]) (D 999 (C [226,865,349,722,878,999,483]) (C [865,349,722,878,243,616,1003])))),
  (30459283345440, (D 994 (D 869 (C [122,495,994,226,865,349,869]) (C [495,994,226,865,349,722,878])) (D 869 (C [122,999,483,226,865,349,869]) (C [999,483,226,865,349,722,878])))),
  (29257766244384, (D 858 (C [468,876,241,376,1001,737,858]) (D 863 (C [95,468,876,241,376,1001,863]) (C [876,241,376,1001,737,228,867])))),
  (29395205197856, (D 1001 (D 858 (C [468,876,241,376,1001,107,858]) (C [95,468,876,241,376,1001,863])) (D 858 (C [468,876,241,1006,350,107,858]) (C [95,468,876,241,1006,350,863])))),
  (29463924674592, (D 997 (C [95,468,876,997,229,602,863]) (D 1001 (C [95,468,876,241,376,1001,863]) (C [95,468,876,241,1006,602,863])))),
  (30323991875616, (D 856 (C [122,495,994,856,214,349,869]) (D 860 (C [109,860,869,122,495,994,604]) (C [122,495,994,604,865,349,869])))),
  (30461430829088, (D 994 (D 856 (C [122,495,994,856,214,349,869]) (C [122,495,994,226,865,349,869])) (D 856 (C [122,999,483,856,214,349,869]) (C [122,999,483,226,865,349,869])))),
  (30530150305824, (D 994 (C [856,214,349,869,122,495,994]) (D 999 (C [483,856,214,349,869,122,999]) (C [110,483,856,214,349,869,1004])))),
  (24717881971744, (D 731 (C [754,371,240,1005,489,610,731]) (D 736 (C [80,754,371,240,1005,489,736]) (C [80,754,371,240,1005,741,449])))),
  (24786601448480, (D 996 (D 736 (C [80,754,371,996,228,489,736]) (C [80,754,371,996,228,741,449])) (D 736 (C [80,754,371,240,1005,489,736]) (C [80,754,371,240,1005,741,449])))),
  (26985624704032, (D 736 (D 745 (C [124,623,996,228,489,736,745]) (C [80,754,623,996,228,489,736])) (D 745 (C [124,623,996,228,741,449,745]) (C [80,754,623,996,228,741,449])))),
  (24855320925216, (D 996 (C [80,754,371,996,228,741,449]) (D 1001 (C [80,754,1001,611,228,741,449]) (C [80,754,371,240,1005,741,449])))),
  (27054344180768, (D 745 (D 996 (C [124,623,996,228,741,449,745]) (C [124,1001,611,228,741,449,745])) (D 996 (C [80,754,623,996,228,741,449]) (C [80,754,1001,611,228,741,449])))),
  (29253367436320, (D 745 (C [228,741,449,745,502,1001,611]) (D 750 (C [228,741,750,241,502,1001,611]) (C [80,754,1001,611,228,741,449])))),
  (25783067415584, (D 729 (C [121,998,356,729,199,747,490]) (D 734 (C [121,998,734,582,199,747,490]) (C [121,998,356,855,738,747,490])))),
  (25851786892320, (D 325 (D 868 (D 729 (D 998 (C [356,729,199,747,490,121,998]) (C [109,356,729,199,747,490,1003])) (D 998 (C [734,582,199,747,490,121,998]) (C [109,734,582,199,747,490,1003]))) (C [121,872,216,155,325,747,490])) (D 729 (D 998 (C [356,729,199,747,490,121,998]) (C [109,356,729,199,747,490,1003])) (D 998 (C [734,330,199,747,490,121,998]) (C [109,734,330,199,747,490,1003])))))
]

private theorem pass10 : block10.all approved = true := by decide +kernel

private def block11 : List (Nat × Cert) := [
  (28050810147872, (D 747 (D 729 (C [109,356,729,199,747,490,1003]) (C [109,734,582,199,747,490,1003])) (D 729 (C [109,356,729,752,243,490,1003]) (C [109,734,582,752,243,490,1003])))),
  (25920506369056, (D 994 (C [109,734,582,199,747,994,856]) (D 998 (C [734,582,199,747,490,121,998]) (C [109,734,582,199,747,490,1003])))),
  (28119529624608, (D 747 (D 994 (C [109,734,582,199,747,994,856]) (C [109,734,582,199,747,490,1003])) (D 994 (C [109,734,582,752,243,994,856]) (C [109,734,582,752,243,490,1003])))),
  (30318552880160, (D 743 (C [109,734,743,122,369,994,856]) (D 747 (C [109,734,582,199,747,994,856]) (C [109,734,582,752,369,994,856])))),
  (26987839296544, (D 858 (C [124,623,996,858,342,715,871]) (D 862 (C [124,623,996,228,489,862,871]) (C [124,623,996,228,867,715,871])))),
  (27056558773280, (D 211 (D 492 (C [124,623,492,459,202,211,871]) (D 858 (D 996 (C [124,623,996,858,342,211,871]) (C [124,1001,611,858,342,211,871])) (D 996 (C [124,623,996,228,867,211,871]) (C [124,1001,611,228,867,211,871])))) (D 858 (D 996 (C [124,623,996,858,216,715,871]) (C [124,1001,611,858,216,715,871])) (D 996 (C [124,623,996,228,867,715,871]) (C [124,1001,611,228,867,715,871]))))),
  (29255582028832, (D 107 (D 120 (D 858 (D 871 (C [107,858,342,715,871,502,1001]) (C [107,858,342,876,241,502,1001])) (D 871 (C [107,228,867,715,871,502,1001]) (C [107,228,867,876,241,502,1001]))) (D 858 (D 871 (C [107,858,342,715,871,124,1001]) (C [107,858,342,876,241,124,1001])) (D 871 (C [107,228,867,715,871,124,1001]) (C [107,228,867,876,241,124,1001])))) (D 120 (C [111,120,241,502,1001,611,228]) (D 858 (D 871 (C [124,1001,611,858,342,715,871]) (C [124,1001,611,858,342,876,241])) (D 871 (C [124,1001,611,228,867,715,871]) (C [124,1001,611,228,867,876,241])))))),
  (27193997726752, (D 996 (C [858,342,715,871,124,623,996]) (D 1001 (C [107,858,342,715,871,124,1001]) (C [107,858,342,715,871,1006,476])))),
  (29393020982304, (D 211 (D 871 (D 1001 (C [107,858,342,211,871,502,1001]) (C [107,858,342,211,871,1006,476])) (D 1001 (C [107,858,342,876,241,502,1001]) (C [107,858,342,876,241,1006,476]))) (D 607 (C [107,858,216,155,311,607,476]) (D 871 (D 1001 (C [107,858,216,715,871,502,1001]) (C [107,858,216,715,871,1006,476])) (D 1001 (C [107,858,216,876,241,502,1001]) (C [107,858,216,876,241,1006,476])))))),
  (28054064927776, (D 855 (C [109,356,855,878,243,490,1003]) (D 860 (C [109,860,596,878,243,490,1003]) (C [243,490,1003,865,475,596,878])))),
  (28122784404512, (D 994 (D 860 (C [109,860,596,878,243,994,730]) (C [243,994,730,865,475,596,878])) (D 860 (C [109,860,596,878,243,490,1003]) (C [243,490,1003,865,475,596,878])))),
  (30321807660064, (D 226 (D 239 (D 478 (C [122,369,994,478,459,202,239]) (D 621 (D 860 (D 869 (C [109,860,869,122,369,994,226]) (C [109,860,596,878,369,994,226])) (D 869 (C [122,369,994,226,865,475,869]) (C [369,994,226,865,475,596,878]))) (D 860 (D 869 (C [109,860,869,122,369,994,226]) (C [109,860,596,878,369,994,226])) (D 869 (C [122,369,994,226,865,475,869]) (C [369,994,226,865,475,596,878]))))) (D 478 (D 621 (C [994,478,459,202,155,311,621]) (D 860 (D 869 (C [109,860,869,122,243,994,226]) (C [109,860,596,878,243,994,226])) (D 869 (C [122,243,994,226,865,475,869]) (C [243,994,226,865,475,596,878])))) (D 621 (D 860 (D 869 (C [109,860,869,122,243,994,226]) (C [109,860,596,878,243,994,226])) (D 869 (C [122,243,994,226,865,475,869]) (C [243,994,226,865,475,596,878]))) (D 860 (D 869 (C [109,860,869,122,243,994,226]) (C [109,860,596,878,243,994,226])) (D 869 (C [122,243,994,226,865,475,869]) (C [243,994,226,865,475,596,878])))))) (D 239 (C [109,230,239,122,369,994,730]) (D 621 (C [109,230,155,311,621,994,730]) (D 478 (D 860 (D 869 (C [109,860,869,122,243,994,478]) (C [109,860,596,878,243,994,478])) (D 869 (C [122,243,994,478,865,475,869]) (C [243,994,478,865,475,596,878]))) (D 860 (D 869 (C [109,860,869,122,243,994,730]) (C [109,860,596,878,243,994,730])) (D 869 (C [122,243,994,730,865,475,869]) (C [243,994,730,865,475,596,878])))))))),
  (28260223357984, (D 994 (C [226,865,475,596,878,243,994]) (D 999 (C [226,865,475,596,878,999,357]) (C [865,475,596,878,243,490,1003])))),
  (30459246613536, (D 994 (D 869 (C [122,369,994,226,865,475,869]) (C [369,994,226,865,475,596,878])) (D 869 (C [122,999,357,226,865,475,869]) (C [999,357,226,865,475,596,878])))),
  (29257729512480, (D 858 (C [342,876,241,502,1001,611,858]) (D 863 (C [95,342,876,241,502,1001,863]) (C [876,241,502,1001,611,228,867])))),
  (29395168465952, (D 858 (D 1001 (C [342,876,241,502,1001,107,858]) (C [342,876,241,1006,476,107,858])) (D 1001 (C [95,342,876,241,502,1001,863]) (C [95,342,876,241,1006,476,863]))))
]

private theorem pass11 : block11.all approved = true := by decide +kernel

private def block12 : List (Nat × Cert) := [
  (29463887942688, (D 997 (C [95,342,876,997,229,476,863]) (D 1001 (C [95,342,876,241,502,1001,863]) (C [95,342,876,241,1006,476,863])))),
  (30323955143712, (D 856 (C [122,369,994,856,214,475,869]) (D 860 (C [109,860,869,122,369,994,730]) (C [122,369,994,730,865,475,869])))),
  (30461394097184, (D 856 (D 994 (C [122,369,994,856,214,475,869]) (C [122,999,357,856,214,475,869])) (D 994 (C [122,369,994,226,865,475,869]) (C [122,999,357,226,865,475,869])))),
  (30530113573920, (D 994 (C [856,214,475,869,122,369,994]) (D 999 (C [609,856,214,475,869,122,999]) (C [110,609,856,214,475,869,1004])))),
  (24719023871008, (D 605 (C [628,371,240,1005,489,862,605]) (D 610 (C [66,628,371,240,1005,489,610]) (C [66,628,371,240,1005,615,435])))),
  (24787743347744, (D 875 (D 591 (D 610 (D 996 (C [66,628,371,996,228,489,610]) (C [66,628,371,240,1005,489,610])) (D 996 (C [66,628,371,996,228,615,435]) (C [66,628,371,240,1005,615,435]))) (D 610 (D 996 (C [66,628,371,996,228,489,610]) (C [66,628,371,240,1005,489,610])) (D 996 (C [66,628,371,996,228,615,435]) (C [66,628,371,240,1005,615,435])))) (D 591 (D 610 (D 996 (C [66,628,371,996,228,489,610]) (C [66,628,371,240,1005,489,610])) (D 996 (C [66,628,371,996,228,615,435]) (C [66,628,371,240,1005,615,435]))) (C [66,628,371,240,879,601,435])))),
  (26986766603296, (D 610 (D 619 (C [124,875,996,228,489,610,619]) (C [66,628,875,996,228,489,610])) (D 619 (C [124,875,996,228,615,435,619]) (C [66,628,875,996,228,615,435])))),
  (24856462824480, (D 996 (C [66,628,371,996,228,615,435]) (D 1001 (C [66,628,1001,863,228,615,435]) (C [66,628,371,240,1005,615,435])))),
  (27055486080032, (D 619 (D 996 (C [124,875,996,228,615,435,619]) (C [124,1001,863,228,615,435,619])) (D 996 (C [66,628,875,996,228,615,435]) (C [66,628,1001,863,228,615,435])))),
  (29254509335584, (D 619 (C [228,615,435,619,502,1001,863]) (D 624 (C [228,615,624,241,502,1001,863]) (C [66,628,1001,863,228,615,435])))),
  (25784176808992, (D 603 (C [121,998,356,603,185,621,490]) (D 608 (C [121,998,608,589,185,621,490]) (C [121,998,356,729,612,621,490])))),
  (25852896285728, (D 742 (D 998 (D 603 (C [356,603,185,621,490,121,998]) (C [608,589,185,621,490,121,998])) (D 603 (C [109,356,603,185,621,490,1003]) (C [109,608,589,185,621,490,1003]))) (D 311 (C [121,746,202,155,311,621,490]) (D 580 (C [121,746,580,316,185,621,490]) (D 998 (D 603 (C [356,603,185,621,490,121,998]) (C [608,316,185,621,490,121,998])) (D 603 (C [109,356,603,185,621,490,1003]) (C [109,608,316,185,621,490,1003]))))))),
  (28051919541280, (D 621 (D 603 (C [109,356,603,185,621,490,1003]) (C [109,608,589,185,621,490,1003])) (D 603 (C [109,356,603,626,243,490,1003]) (C [109,608,589,626,243,490,1003])))),
  (25921615762464, (D 994 (C [109,608,589,185,621,994,730]) (D 998 (C [608,589,185,621,490,121,998]) (C [109,608,589,185,621,490,1003])))),
  (28120639018016, (D 621 (D 994 (C [109,608,589,185,621,994,730]) (C [109,608,589,185,621,490,1003])) (D 994 (C [109,608,589,626,243,994,730]) (C [109,608,589,626,243,490,1003])))),
  (30319662273568, (D 617 (C [109,608,617,122,369,994,730]) (D 621 (C [109,608,589,185,621,994,730]) (C [109,608,589,626,369,994,730]))))
]

private theorem pass12 : block12.all approved = true := by decide +kernel

private def block13 : List (Nat × Cert) := [
  (26987875996704, (D 858 (C [124,749,996,858,342,589,871]) (D 862 (C [124,749,996,228,489,862,871]) (C [124,749,996,228,867,589,871])))),
  (27056595473440, (D 211 (D 492 (C [124,749,492,445,188,211,871]) (D 858 (D 996 (C [124,749,996,858,342,211,871]) (C [124,1001,737,858,342,211,871])) (D 996 (C [124,749,996,228,867,211,871]) (C [124,1001,737,228,867,211,871])))) (D 858 (D 996 (C [124,749,996,858,216,589,871]) (C [124,1001,737,858,216,589,871])) (D 996 (C [124,749,996,228,867,589,871]) (C [124,1001,737,228,867,589,871]))))),
  (29255618728992, (D 120 (D 107 (D 858 (D 871 (C [502,1001,107,858,342,589,871]) (C [241,502,1001,107,858,342,876])) (D 871 (C [502,1001,107,228,867,589,871]) (C [241,502,1001,107,228,867,876]))) (C [120,241,502,1001,737,228,111])) (D 107 (D 858 (D 871 (C [107,858,342,589,871,124,1001]) (C [107,858,342,876,241,124,1001])) (D 871 (C [107,228,867,589,871,124,1001]) (C [107,228,867,876,241,124,1001]))) (D 858 (D 871 (C [124,1001,737,858,342,589,871]) (C [124,1001,737,858,342,876,241])) (D 871 (C [124,1001,737,228,867,589,871]) (C [124,1001,737,228,867,876,241])))))),
  (27194034426912, (D 996 (C [858,342,589,871,124,749,996]) (D 1001 (C [107,858,342,589,871,124,1001]) (C [107,858,342,589,871,1006,476])))),
  (29393057682464, (D 1001 (D 871 (C [107,858,342,589,871,502,1001]) (C [107,858,342,876,241,502,1001])) (D 871 (C [107,858,342,589,871,1006,476]) (C [107,858,342,876,241,1006,476])))),
  (28054101627936, (D 855 (C [109,356,855,878,243,490,1003]) (D 860 (C [109,860,722,878,243,490,1003]) (C [243,490,1003,865,475,722,878])))),
  (28122821104672, (D 994 (D 860 (C [109,860,722,878,243,994,604]) (C [243,994,604,865,475,722,878])) (D 860 (C [109,860,722,878,243,490,1003]) (C [243,490,1003,865,475,722,878])))),
  (30321844360224, (D 239 (D 226 (D 478 (C [122,369,994,478,445,188,239]) (D 869 (D 860 (C [109,860,869,122,369,994,226]) (C [122,369,994,226,865,475,869])) (D 860 (C [109,860,722,878,369,994,226]) (C [369,994,226,865,475,722,878])))) (C [109,230,239,122,369,994,604])) (D 869 (D 860 (C [109,860,869,122,243,994,604]) (C [122,243,994,604,865,475,869])) (D 860 (C [109,860,722,878,243,994,604]) (C [243,994,604,865,475,722,878]))))),
  (28260260058144, (D 994 (C [226,865,475,722,878,243,994]) (D 999 (C [226,865,475,722,878,999,357]) (C [865,475,722,878,243,490,1003])))),
  (30459283313696, (D 994 (D 869 (C [122,369,994,226,865,475,869]) (C [369,994,226,865,475,722,878])) (D 869 (C [122,999,357,226,865,475,869]) (C [999,357,226,865,475,722,878])))),
  (29257766212640, (D 858 (C [342,876,241,502,1001,737,858]) (D 863 (C [95,342,876,241,502,1001,863]) (C [876,241,502,1001,737,228,867])))),
  (29395205166112, (D 1001 (D 858 (C [342,876,241,502,1001,107,858]) (C [95,342,876,241,502,1001,863])) (D 858 (C [342,876,241,1006,476,107,858]) (C [95,342,876,241,1006,476,863])))),
  (29463924642848, (D 997 (C [95,342,876,997,229,476,863]) (D 1001 (C [95,342,876,241,502,1001,863]) (C [95,342,876,241,1006,476,863])))),
  (30323991843872, (D 856 (C [122,369,994,856,214,475,869]) (D 860 (C [109,860,869,122,369,994,604]) (C [122,369,994,604,865,475,869])))),
  (30461430797344, (D 994 (D 856 (C [122,369,994,856,214,475,869]) (C [122,369,994,226,865,475,869])) (D 856 (C [122,999,357,856,214,475,869]) (C [122,999,357,226,865,475,869])))),
  (30530150274080, (D 994 (C [856,214,475,869,122,369,994]) (D 999 (C [735,856,214,475,869,122,999]) (C [110,735,856,214,475,869,1004]))))
]

private theorem pass13 : block13.all approved = true := by decide +kernel

private def block14 : List (Nat × Cert) := [
  (24719023904800, (D 605 (C [628,497,240,1005,363,862,605]) (D 610 (C [66,628,497,240,1005,363,610]) (C [66,628,497,240,1005,615,309])))),
  (24787743381536, (D 591 (D 875 (D 610 (D 996 (C [66,628,497,996,228,363,610]) (C [66,628,497,240,1005,363,610])) (D 996 (C [66,628,497,996,228,615,309]) (C [66,628,497,240,1005,615,309]))) (D 610 (D 996 (C [66,628,497,996,228,363,610]) (C [66,628,497,240,1005,363,610])) (D 996 (C [66,628,497,996,228,615,309]) (C [66,628,497,240,1005,615,309])))) (D 875 (D 610 (D 996 (C [66,628,497,996,228,363,610]) (C [66,628,497,240,1005,363,610])) (D 996 (C [66,628,497,996,228,615,309]) (C [66,628,497,240,1005,615,309]))) (C [66,628,497,240,879,601,309])))),
  (26986766637088, (D 619 (D 610 (C [124,497,996,228,363,610,619]) (C [124,497,996,228,615,309,619])) (D 610 (C [66,628,497,996,228,363,610]) (C [66,628,497,996,228,615,309])))),
  (24856462858272, (D 996 (C [66,628,497,996,228,615,309]) (D 1001 (C [66,628,1001,863,228,615,309]) (C [66,628,497,240,1005,615,309])))),
  (27055486113824, (D 619 (D 996 (C [124,497,996,228,615,309,619]) (C [124,1001,863,228,615,309,619])) (D 996 (C [66,628,497,996,228,615,309]) (C [66,628,1001,863,228,615,309])))),
  (29254509369376, (D 619 (C [228,615,309,619,376,1001,863]) (D 624 (C [228,615,624,241,376,1001,863]) (C [66,628,1001,863,228,615,309])))),
  (25784176842784, (D 603 (C [121,998,482,603,185,621,364]) (D 608 (C [121,998,608,442,185,621,364]) (C [121,998,482,729,612,621,364])))),
  (25852896319520, (D 580 (D 742 (D 603 (D 998 (C [482,603,185,621,364,121,998]) (C [109,482,603,185,621,364,1003])) (D 998 (C [608,442,185,621,364,121,998]) (C [109,608,442,185,621,364,1003]))) (C [121,746,580,442,185,621,364])) (D 742 (D 603 (D 998 (C [482,603,185,621,364,121,998]) (C [109,482,603,185,621,364,1003])) (D 998 (C [608,442,185,621,364,121,998]) (C [109,608,442,185,621,364,1003]))) (D 603 (D 998 (C [482,603,185,621,364,121,998]) (C [109,482,603,185,621,364,1003])) (D 998 (C [608,442,185,621,364,121,998]) (C [109,608,442,185,621,364,1003])))))),
  (28051919575072, (D 621 (D 603 (C [109,482,603,185,621,364,1003]) (C [109,608,442,185,621,364,1003])) (D 603 (C [109,482,603,626,243,364,1003]) (C [109,608,442,626,243,364,1003])))),
  (25921615796256, (D 994 (C [109,608,442,185,621,994,730]) (D 998 (C [608,442,185,621,364,121,998]) (C [109,608,442,185,621,364,1003])))),
  (28120639051808, (D 621 (D 994 (C [109,608,442,185,621,994,730]) (C [109,608,442,185,621,364,1003])) (D 994 (C [109,608,442,626,243,994,730]) (C [109,608,442,626,243,364,1003])))),
  (30319662307360, (D 617 (C [109,608,617,122,495,994,730]) (D 621 (C [109,608,442,185,621,994,730]) (C [109,608,442,626,495,994,730])))),
  (26987876030496, (D 858 (C [124,497,996,858,468,589,871]) (D 862 (C [124,497,996,228,363,862,871]) (C [124,497,996,228,867,589,871])))),
  (27056595507232, (D 366 (D 211 (C [124,497,366,319,188,211,871]) (D 337 (D 996 (D 858 (C [124,497,996,858,216,337,871]) (C [124,497,996,228,867,337,871])) (D 858 (C [124,1001,737,858,216,337,871]) (C [124,1001,737,228,867,337,871]))) (C [124,497,366,347,216,589,871]))) (D 996 (D 858 (C [124,497,996,858,468,589,871]) (C [124,497,996,228,867,589,871])) (D 858 (C [124,1001,737,858,468,589,871]) (C [124,1001,737,228,867,589,871]))))),
  (29255618762784, (D 120 (D 480 (D 107 (D 871 (D 858 (C [376,1001,107,858,468,589,871]) (C [376,1001,107,228,867,589,871])) (D 858 (C [241,376,1001,107,858,468,876]) (C [241,376,1001,107,228,867,876]))) (C [120,241,376,1001,737,228,111])) (C [83,120,241,376,1001,485,452])) (D 871 (D 858 (C [124,1001,737,858,468,589,871]) (C [124,1001,737,228,867,589,871])) (D 858 (C [124,1001,737,858,468,876,241]) (C [124,1001,737,228,867,876,241]))))),
  (27194034460704, (D 996 (C [858,468,589,871,124,497,996]) (D 1001 (C [107,858,468,589,871,124,1001]) (C [107,858,468,589,871,1006,350]))))
]

private theorem pass14 : block14.all approved = true := by decide +kernel

private def block15 : List (Nat × Cert) := [
  (29393057716256, (D 1001 (D 871 (C [107,858,468,589,871,376,1001]) (C [107,858,468,876,241,376,1001])) (D 871 (C [107,858,468,589,871,1006,350]) (C [107,858,468,876,241,1006,350])))),
  (28054101661728, (D 855 (C [109,482,855,878,243,364,1003]) (D 860 (C [109,860,722,878,243,364,1003]) (C [243,364,1003,865,349,722,878])))),
  (28122821138464, (D 495 (D 994 (D 860 (C [109,860,722,878,243,994,604]) (C [243,994,604,865,349,722,878])) (D 860 (C [109,860,722,878,243,364,1003]) (C [243,364,1003,865,349,722,878]))) (D 92 (C [83,92,878,243,364,499,452]) (D 466 (C [97,722,878,243,364,499,466]) (D 994 (D 860 (C [470,878,243,994,604,109,860]) (C [97,470,878,243,994,604,865])) (D 860 (C [470,878,243,364,1003,109,860]) (C [97,470,878,243,364,1003,865]))))))),
  (30321844394016, (D 239 (D 352 (C [122,495,994,352,319,188,239]) (D 226 (D 869 (D 860 (C [109,860,869,122,495,994,226]) (C [122,495,994,226,865,349,869])) (D 860 (C [109,860,722,878,495,994,226]) (C [495,994,226,865,349,722,878]))) (C [109,230,239,122,495,994,604]))) (D 869 (D 860 (C [109,860,869,122,243,994,604]) (C [122,243,994,604,865,349,869])) (D 860 (C [109,860,722,878,243,994,604]) (C [243,994,604,865,349,722,878]))))),
  (28260260091936, (D 994 (C [226,865,349,722,878,243,994]) (D 999 (C [226,865,349,722,878,999,483]) (C [865,349,722,878,243,364,1003])))),
  (30459283347488, (D 994 (D 869 (C [122,495,994,226,865,349,869]) (C [495,994,226,865,349,722,878])) (D 869 (C [122,999,483,226,865,349,869]) (C [999,483,226,865,349,722,878])))),
  (29257766246432, (D 858 (C [468,876,241,376,1001,737,858]) (D 863 (C [95,468,876,241,376,1001,863]) (C [876,241,376,1001,737,228,867])))),
  (29395205199904, (D 1001 (D 858 (C [468,876,241,376,1001,107,858]) (C [95,468,876,241,376,1001,863])) (D 858 (C [468,876,241,1006,350,107,858]) (C [95,468,876,241,1006,350,863])))),
  (29463924676640, (D 997 (C [95,468,876,997,229,350,863]) (D 1001 (C [95,468,876,241,376,1001,863]) (C [95,468,876,241,1006,350,863])))),
  (30323991877664, (D 856 (C [122,495,994,856,214,349,869]) (D 860 (C [109,860,869,122,495,994,604]) (C [122,495,994,604,865,349,869])))),
  (30461430831136, (D 994 (D 856 (C [122,495,994,856,214,349,869]) (C [122,495,994,226,865,349,869])) (D 856 (C [122,999,483,856,214,349,869]) (C [122,999,483,226,865,349,869])))),
  (30530150307872, (D 994 (C [856,214,349,869,122,495,994]) (D 999 (C [483,856,214,349,869,122,999]) (C [110,483,856,214,349,869,1004])))),
  (22449064480864, (C [36,318,628,245,170,480,111])),
  (22519931441248, (C [36,318,628,245,170,466,97])),
  (24718954696800, (D 106 (D 323 (D 240 (D 731 (C [754,497,240,1005,363,106,731]) (D 736 (C [80,754,497,240,1005,363,736]) (C [80,754,497,240,1005,741,323]))) (D 618 (D 731 (C [754,245,170,466,97,106,731]) (D 736 (C [80,754,245,618,1005,363,736]) (C [80,754,245,618,1005,741,323]))) (C [36,318,628,245,170,466,97]))) (D 240 (D 731 (C [754,497,240,1005,363,106,731]) (D 736 (C [754,497,240,1005,363,736,80]) (C [754,497,240,1005,741,575,80]))) (C [36,332,754,245,170,466,97]))) (D 323 (D 240 (D 731 (C [754,497,240,1005,111,862,731]) (D 736 (C [80,754,497,240,1005,111,736]) (C [80,754,497,240,1005,741,323]))) (D 618 (D 731 (C [754,245,618,1005,111,862,731]) (D 736 (C [80,754,245,618,1005,111,736]) (C [80,754,245,618,1005,741,323]))) (C [36,318,628,245,170,466,97]))) (D 240 (C [36,332,754,497,240,1005,111]) (C [36,332,754,245,170,466,97]))))),
  (22588650917984, (C [36,318,628,245,170,466,97]))
]

private theorem pass15 : block15.all approved = true := by decide +kernel

private def block16 : List (Nat × Cert) := [
  (24787674173536, (D 323 (D 736 (D 996 (C [80,754,497,996,228,363,736]) (D 240 (C [80,754,497,240,1005,363,736]) (D 618 (C [80,754,245,618,1005,363,736]) (C [36,318,628,245,170,466,97])))) (D 996 (C [80,754,497,996,228,741,323]) (D 240 (C [80,754,497,240,1005,741,323]) (D 618 (C [80,754,245,618,1005,741,323]) (C [36,318,628,245,170,466,97]))))) (D 240 (D 875 (D 736 (D 996 (C [754,497,996,228,363,736,80]) (C [754,497,240,1005,363,736,80])) (D 996 (C [754,497,996,228,741,575,80]) (C [754,497,240,1005,741,575,80]))) (C [36,332,754,497,240,879,97])) (C [36,332,754,245,170,466,97])))),
  (26986697429088, (D 745 (D 736 (C [124,497,996,228,363,736,745]) (C [124,497,996,228,741,575,745])) (D 736 (C [80,754,497,996,228,363,736]) (C [80,754,497,996,228,741,575])))),
  (22657370394720, (C [36,318,628,245,170,466,97])),
  (24856393650272, (D 996 (C [80,754,497,996,228,741,575]) (D 1001 (C [80,754,1001,863,228,741,575]) (D 240 (C [80,754,497,240,1005,741,575]) (D 618 (C [80,754,245,618,1005,741,575]) (C [36,318,628,245,170,466,97])))))),
  (27055416905824, (D 745 (D 996 (C [124,497,996,228,741,575,745]) (C [124,1001,863,228,741,575,745])) (D 996 (C [80,754,497,996,228,741,575]) (C [80,754,1001,863,228,741,575])))),
  (29254440161376, (D 745 (C [228,741,575,745,376,1001,863]) (D 750 (D 241 (C [228,741,750,241,376,1001,863]) (D 619 (C [228,741,750,619,376,1001,863]) (C [36,318,628,245,170,466,97]))) (C [80,754,1001,863,228,741,575])))),
  (24890753388640, (C [36,318,614,231,170,466,97])),
  (27089776644192, (C [36,318,614,231,170,466,97])),
  (29288799899744, (C [36,318,614,231,170,466,97])),
  (24892900872288, (D 717 (D 92 (C [754,497,996,879,349,92,717]) (D 466 (C [36,318,614,231,170,466,97]) (C [754,497,996,879,97,470,717]))) (D 722 (C [80,754,497,996,879,349,722]) (C [80,754,497,996,879,727,575])))),
  (24895048355936, (D 722 (D 870 (C [80,754,497,870,214,349,722]) (C [80,754,497,996,879,349,722])) (D 870 (C [80,754,497,870,214,727,575]) (C [80,754,497,996,879,727,575])))),
  (27094071611488, (D 722 (D 745 (C [124,497,870,214,349,722,745]) (C [80,754,497,870,214,349,722])) (D 745 (C [124,497,870,214,727,575,745]) (C [80,754,497,870,214,727,575])))),
  (24897195839584, (D 870 (C [80,754,497,870,214,727,575]) (D 875 (D 93 (C [80,754,875,93,214,727,575]) (D 466 (C [36,318,614,231,170,466,97]) (C [80,754,875,471,214,727,575]))) (C [80,754,497,996,879,727,575])))),
  (27096219095136, (D 323 (D 466 (C [318,614,231,170,466,727,323]) (D 861 (C [318,614,861,471,214,727,323]) (D 745 (D 870 (C [124,497,870,214,727,323,745]) (C [124,875,471,214,727,323,745])) (D 870 (C [80,754,497,870,214,727,323]) (C [80,754,875,471,214,727,323]))))) (D 745 (D 870 (C [124,497,870,214,727,575,745]) (D 93 (C [93,214,727,575,745,124,875]) (D 466 (C [36,318,614,231,170,466,97]) (C [124,875,471,214,727,575,745])))) (D 870 (C [754,497,870,214,727,575,80]) (D 93 (C [754,875,93,214,727,575,80]) (D 466 (C [36,318,614,231,170,466,97]) (C [36,332,754,875,471,214,97]))))))),
  (29295242350688, (D 323 (D 466 (C [318,614,231,170,466,727,323]) (D 745 (C [214,727,323,745,376,875,471]) (D 750 (C [214,727,750,997,376,875,471]) (C [80,754,875,471,214,727,323])))) (D 619 (D 93 (D 745 (C [93,214,727,575,745,376,875]) (D 750 (C [93,214,727,750,619,376,875]) (C [754,875,93,214,727,575,80]))) (D 466 (C [36,318,614,231,170,466,97]) (D 745 (C [214,727,575,745,376,875,471]) (D 750 (C [214,727,750,619,376,875,471]) (C [36,332,754,875,471,214,97]))))) (D 93 (D 745 (C [875,93,214,727,575,745,376]) (D 750 (C [875,93,214,727,750,997,376]) (C [875,93,214,727,575,80,754]))) (D 466 (C [36,318,614,231,170,466,97]) (C [36,318,628,875,471,214,97])))))),
  (22485605257312, (C [36,318,628,245,170,466,97]))
]

private theorem pass16 : block16.all approved = true := by decide +kernel

private def block17 : List (Nat × Cert) := [
  (25784140140640, (D 729 (C [121,998,230,729,199,747,364]) (D 734 (C [121,998,734,456,199,747,364]) (C [121,998,230,603,738,747,364])))),
  (22554324734048, (C [36,318,628,245,170,466,97])),
  (25852859617376, (D 998 (D 729 (C [482,729,199,747,364,121,998]) (C [734,456,199,747,364,121,998])) (D 729 (C [109,482,729,199,747,364,1003]) (C [109,734,456,199,747,364,1003])))),
  (28051882872928, (D 729 (D 747 (C [109,482,729,199,747,616,1003]) (C [109,482,729,752,243,616,1003])) (D 747 (C [109,734,456,199,747,616,1003]) (C [109,734,456,752,243,616,1003])))),
  (22623044210784, (C [36,318,628,245,170,466,97])),
  (25921579094112, (D 994 (C [109,734,456,199,747,994,604]) (D 998 (C [734,456,199,747,364,121,998]) (C [109,734,456,199,747,364,1003])))),
  (28120602349664, (D 747 (D 994 (C [109,734,456,199,747,994,604]) (C [109,734,456,199,747,616,1003])) (D 994 (C [109,734,456,752,243,994,604]) (C [109,734,456,752,243,616,1003])))),
  (30319625605216, (D 743 (C [109,734,743,122,243,994,604]) (D 747 (C [109,734,456,199,747,994,604]) (C [109,734,456,752,243,994,604])))),
  (25990298570848, (C [36,318,614,231,170,466,97])),
  (28189321826400, (C [36,318,614,231,170,466,97])),
  (30388345081952, (C [36,318,614,231,170,466,97])),
  (25991372312672, (D 715 (C [121,872,216,715,199,747,364]) (D 720 (C [121,872,720,456,199,747,364]) (C [121,872,216,589,724,747,364])))),
  (25993519796320, (D 715 (D 872 (C [468,715,199,747,364,121,872]) (C [95,468,715,199,747,364,877])) (D 872 (C [720,456,199,747,364,121,872]) (C [95,720,456,199,747,364,877])))),
  (28192543051872, (D 715 (D 747 (C [95,468,715,199,747,616,877]) (C [95,468,715,752,243,616,877])) (D 747 (C [95,720,456,199,747,616,877]) (C [95,720,456,752,243,616,877])))),
  (25995667279968, (D 868 (C [95,720,456,199,747,868,590]) (D 872 (C [720,456,199,747,364,121,872]) (C [95,720,456,199,747,364,877])))),
  (28194690535520, (D 868 (D 747 (C [95,720,456,199,747,868,590]) (C [95,720,456,752,243,868,590])) (D 747 (C [95,720,456,199,747,616,877]) (C [95,720,456,752,243,616,877]))))
]

private theorem pass17 : block17.all approved = true := by decide +kernel

private def block18 : List (Nat × Cert) := [
  (30393713791072, (D 743 (C [95,720,743,122,243,868,590]) (D 747 (C [95,720,456,199,747,868,590]) (C [95,720,456,752,243,868,590])))),
  (22521105846368, (C [36,318,628,245,170,452,83])),
  (22589825323104, (C [36,318,628,245,170,452,83])),
  (26987871834208, (D 858 (C [124,497,996,858,216,589,871]) (D 862 (C [124,497,996,228,363,862,871]) (C [124,497,996,228,867,589,871])))),
  (22658544799840, (C [36,318,628,245,170,452,83])),
  (27056591310944, (D 996 (D 858 (C [124,497,996,858,216,589,871]) (C [124,497,996,228,867,589,871])) (D 858 (C [124,1001,737,858,216,589,871]) (C [124,1001,737,228,867,589,871])))),
  (29255614566496, (D 480 (D 858 (D 871 (C [216,589,871,376,1001,737,858]) (D 241 (C [216,876,241,376,1001,737,858]) (D 619 (C [216,876,619,376,1001,737,858]) (C [36,318,628,245,170,452,83])))) (D 871 (C [867,589,871,376,1001,737,228]) (D 241 (C [867,876,241,376,1001,737,228]) (D 619 (C [170,480,867,876,619,376,245]) (C [36,318,628,245,170,452,83]))))) (D 619 (D 120 (C [83,120,619,376,1001,485,452]) (D 858 (D 871 (C [124,1001,485,858,216,589,871]) (C [124,1001,485,858,216,876,619])) (D 871 (C [124,1001,485,228,867,589,871]) (C [124,1001,485,228,867,876,619])))) (C [36,318,628,1001,485,452,83])))),
  (25991439421536, (C [36,318,614,231,170,452,83])),
  (27090951049312, (C [36,318,614,231,170,452,83])),
  (29289974304864, (C [36,318,614,231,170,452,83])),
  (27194030264416, (D 996 (C [858,216,589,871,124,497,996]) (D 1001 (C [107,858,216,589,871,124,1001]) (C [107,858,216,589,871,1006,350])))),
  (29393053519968, (D 1001 (D 871 (C [107,858,216,589,871,376,1001]) (D 241 (C [107,858,216,876,241,376,1001]) (D 619 (C [107,858,216,876,619,376,1001]) (C [36,318,628,245,170,452,83])))) (D 871 (C [107,858,216,589,871,1006,350]) (D 241 (C [107,858,216,876,241,1006,350]) (D 619 (C [107,858,216,876,619,1006,350]) (C [36,318,628,245,170,452,83])))))),
  (22556539326560, (C [36,318,628,245,170,452,83])),
  (28054097465440, (D 855 (C [109,482,855,878,243,616,1003]) (D 860 (C [109,860,722,878,243,616,1003]) (C [243,616,1003,865,349,722,878])))),
  (22625258803296, (C [36,318,628,245,170,452,83])),
  (28122816942176, (D 92 (D 495 (D 860 (D 994 (C [92,878,243,994,604,109,860]) (C [92,878,243,616,1003,109,860])) (D 994 (C [92,878,243,994,604,865,349]) (C [92,878,243,616,1003,865,349]))) (C [83,92,878,243,616,499,452])) (D 860 (D 994 (C [722,878,243,994,604,109,860]) (C [722,878,243,616,1003,109,860])) (D 994 (C [97,722,878,243,994,604,865]) (C [97,722,878,243,616,1003,865])))))
]

private theorem pass18 : block18.all approved = true := by decide +kernel

private def block19 : List (Nat × Cert) := [
  (30321840197728, (D 869 (D 860 (C [109,860,869,122,243,994,604]) (C [122,243,994,604,865,349,869])) (D 860 (C [109,860,722,878,243,994,604]) (C [243,994,604,865,349,722,878])))),
  (24893001535584, (C [36,318,614,231,170,452,83])),
  (28191536418912, (C [36,318,614,231,170,452,83])),
  (30390559674464, (C [36,318,614,231,170,452,83])),
  (28260255895648, (D 994 (D 604 (C [243,994,604,865,349,722,878]) (D 226 (C [226,865,349,722,878,243,994]) (C [36,318,614,231,170,452,83]))) (D 999 (D 604 (C [349,722,878,999,483,604,865]) (D 226 (C [483,226,865,349,722,878,999]) (C [36,318,614,231,170,452,83]))) (C [243,616,1003,865,349,722,878])))),
  (30459279151200, (D 869 (D 92 (D 994 (D 604 (C [122,243,994,604,865,349,869]) (D 226 (C [226,865,349,869,122,243,994]) (C [36,318,614,231,170,452,83]))) (D 604 (C [122,999,483,604,865,349,869]) (D 226 (C [483,226,865,349,869,122,999]) (C [36,318,614,231,170,452,83])))) (D 994 (D 604 (C [97,869,122,243,994,604,865]) (D 226 (C [36,318,614,483,226,865,97]) (C [36,318,614,231,170,452,83]))) (D 604 (C [97,869,122,999,483,604,865]) (D 226 (C [36,318,614,483,226,865,97]) (C [36,318,614,231,170,452,83]))))) (D 92 (D 994 (D 604 (C [92,878,243,994,604,865,349]) (D 226 (C [226,865,349,92,878,243,994]) (C [36,318,614,231,170,452,83]))) (D 226 (C [92,878,999,483,226,865,349]) (C [83,92,878,999,231,170,452]))) (D 994 (D 604 (C [97,722,878,243,994,604,865]) (D 226 (C [36,318,614,483,226,865,97]) (C [36,318,614,231,170,452,83]))) (D 604 (C [97,722,878,999,483,604,865]) (D 226 (C [36,318,614,483,226,865,97]) (C [36,318,614,231,170,452,83]))))))),
  (22591972806752, (C [36,318,628,245,170,452,83])),
  (22660692283488, (C [36,318,628,245,170,452,83])),
  (29257762050144, (D 480 (D 720 (D 107 (D 241 (D 858 (C [468,876,241,376,1001,107,858]) (D 863 (C [95,468,876,241,376,1001,863]) (C [876,241,376,1001,107,228,867]))) (D 619 (C [876,619,376,245,170,452,720]) (C [36,318,628,245,170,452,83]))) (D 619 (D 858 (C [468,876,619,376,1001,737,858]) (D 863 (C [95,468,876,619,376,1001,863]) (C [876,619,376,1001,737,228,867]))) (C [36,318,628,1001,737,228,111]))) (D 107 (D 241 (D 858 (C [468,876,241,376,1001,107,858]) (D 863 (C [95,468,876,241,376,1001,863]) (C [876,241,376,1001,107,228,867]))) (D 619 (D 858 (C [468,876,619,376,1001,107,858]) (D 863 (C [95,468,876,619,376,1001,863]) (C [876,619,376,245,170,480,867]))) (C [36,318,628,245,170,452,83]))) (D 619 (D 858 (C [468,876,619,376,1001,737,858]) (D 863 (C [95,468,876,619,376,1001,863]) (C [876,619,376,1001,737,228,867]))) (C [36,318,628,1001,737,228,111])))) (D 619 (D 858 (C [468,876,619,376,1001,485,858]) (D 863 (C [95,468,876,619,376,1001,863]) (C [876,619,376,1001,485,228,867]))) (C [36,318,628,1001,485,452,83])))),
  (25993586905184, (C [36,318,614,231,170,452,83])),
  (28192610160736, (C [36,318,614,231,170,452,83])),
  (29292121788512, (C [36,318,614,231,170,452,83])),
  (29395201003616, (D 858 (D 720 (D 1001 (D 241 (C [468,876,241,376,1001,107,858]) (D 619 (C [876,619,376,245,170,452,720]) (C [36,318,628,245,170,452,83]))) (D 241 (C [468,876,241,1006,350,107,858]) (D 619 (C [876,619,376,245,170,452,720]) (C [36,318,628,245,170,452,83])))) (D 1001 (D 241 (C [468,876,241,376,1001,107,858]) (D 619 (C [468,876,619,376,1001,107,858]) (C [36,318,628,245,170,452,83]))) (D 241 (C [468,876,241,1006,350,107,858]) (D 619 (C [468,876,619,1006,350,107,858]) (C [36,318,628,245,170,452,83]))))) (D 720 (D 1001 (D 241 (C [95,468,876,241,376,1001,863]) (D 619 (C [876,619,376,245,170,452,720]) (C [36,318,628,245,170,452,83]))) (D 241 (C [95,468,876,241,1006,350,863]) (D 619 (C [876,619,376,245,170,452,720]) (C [36,318,628,245,170,452,83])))) (D 1001 (D 619 (C [95,468,876,619,376,1001,863]) (C [36,318,628,1001,863,725,83])) (D 241 (C [95,468,876,241,1006,350,863]) (D 619 (C [95,468,876,619,1006,350,863]) (C [36,318,628,245,170,452,83]))))))),
  (29463920480352, (D 997 (C [95,468,876,997,229,602,863]) (D 1001 (D 241 (C [95,468,876,241,376,1001,863]) (D 619 (C [95,468,876,619,376,1001,863]) (C [36,318,628,245,170,452,83]))) (D 241 (C [95,468,876,241,1006,602,863]) (D 619 (C [95,468,876,619,1006,602,863]) (C [36,318,628,245,170,452,83])))))),
  (22627406286944, (C [36,318,628,245,170,452,83])),
  (30323987681376, (D 856 (C [122,243,994,856,214,349,869]) (D 860 (C [109,860,869,122,243,994,604]) (C [122,243,994,604,865,349,869]))))
]

private theorem pass19 : block19.all approved = true := by decide +kernel

private def block20 : List (Nat × Cert) := [
  (24895149019232, (C [36,318,614,231,170,452,83])),
  (27094172274784, (C [36,318,614,231,170,452,83])),
  (30392707158112, (C [36,318,614,231,170,452,83])),
  (30461426634848, (D 994 (D 856 (C [122,243,994,856,214,349,869]) (D 604 (C [122,243,994,604,865,349,869]) (D 226 (C [226,865,349,869,122,243,994]) (C [36,318,614,231,170,452,83])))) (D 856 (C [122,999,483,856,214,349,869]) (D 604 (C [122,999,483,604,865,349,869]) (D 226 (C [483,226,865,349,869,122,999]) (C [36,318,614,231,170,452,83])))))),
  (30530146111584, (D 994 (C [856,214,349,869,122,243,994]) (D 999 (C [483,856,214,349,869,122,999]) (C [110,483,856,214,349,869,1004])))),
  (22662839767136, (C [36,318,628,245,170,452,83])),
  (25995734388832, (C [36,318,614,231,170,452,83])),
  (28194757644384, (C [36,318,614,231,170,452,83])),
  (30393780899936, (C [36,318,614,231,170,452,83])),
  (24897296502880, (C [36,318,614,231,170,452,83])),
  (27096319758432, (C [36,318,614,231,170,452,83])),
  (29295343013984, (C [36,318,614,231,170,452,83])),
  (26066601349216, (C [36,318,600,217,170,452,83])),
  (28265624604768, (C [36,318,600,217,170,452,83])),
  (30464647860320, (C [36,318,600,217,170,452,83])),
  (27200472715360, (C [36,318,600,217,170,452,83]))
]

private theorem pass20 : block20.all approved = true := by decide +kernel

private def block21 : List (Nat × Cert) := [
  (29399495970912, (C [36,318,600,217,170,452,83])),
  (28334344081504, (C [36,318,600,217,170,452,83])),
  (30533367337056, (C [36,318,600,217,170,452,83])),
  (29468215447648, (C [36,318,600,217,170,452,83])),
  (30602086813792, (C [36,318,600,217,170,452,83])),
  (27094205829216, (D 718 (C [124,497,870,718,202,575,745]) (D 722 (C [124,497,870,214,349,722,745]) (C [124,497,870,214,727,575,745])))),
  (27096353312864, (D 718 (D 870 (C [124,497,870,718,202,575,745]) (D 93 (C [93,718,202,575,745,124,875]) (D 466 (C [36,318,614,231,170,466,97]) (C [124,875,471,718,202,575,745])))) (D 870 (C [124,497,870,214,727,575,745]) (D 93 (C [93,214,727,575,745,124,875]) (D 466 (C [36,318,614,231,170,466,97]) (C [124,875,471,214,727,575,745])))))),
  (29295376568416, (D 745 (D 619 (D 718 (D 93 (C [93,718,202,575,745,376,875]) (D 466 (C [36,318,614,231,170,466,97]) (C [202,575,745,376,875,471,718]))) (D 93 (C [93,214,727,575,745,376,875]) (D 466 (C [36,318,614,231,170,466,97]) (C [575,745,376,875,471,214,727])))) (D 718 (D 93 (C [875,93,718,202,575,745,376]) (D 466 (C [36,318,614,231,170,466,97]) (C [36,318,628,875,471,214,97]))) (D 93 (C [875,93,214,727,575,745,376]) (D 466 (C [36,318,614,231,170,466,97]) (C [36,318,628,875,471,214,97]))))) (D 619 (D 718 (D 93 (C [93,718,202,750,619,376,875]) (D 466 (C [36,318,614,231,170,466,97]) (C [202,750,619,376,875,471,718]))) (D 466 (C [614,231,170,466,727,750,619]) (C [750,619,376,875,471,214,727]))) (D 718 (D 93 (C [875,93,718,202,750,997,376]) (D 466 (C [36,318,614,231,170,466,97]) (C [36,318,628,875,471,214,97]))) (D 93 (C [875,93,214,727,750,997,376]) (D 466 (C [36,318,614,231,170,466,97]) (C [36,318,628,875,471,214,97]))))))),
  (27200506269792, (D 996 (C [732,202,575,745,124,497,996]) (D 1001 (C [107,732,202,575,745,124,1001]) (C [107,732,202,575,745,1006,350])))),
  (29399529525344, (D 745 (D 1001 (C [107,732,202,575,745,376,1001]) (C [107,732,202,575,745,1006,350])) (D 1001 (C [107,732,202,750,871,376,1001]) (C [107,732,202,750,871,1006,350])))),
  (28192677269600, (D 715 (C [95,468,715,752,243,616,877]) (D 720 (D 452 (D 78 (C [78,752,243,616,877,95,720]) (C [36,318,614,231,170,452,83])) (C [95,720,456,752,243,616,877])) (D 452 (D 78 (C [335,78,752,243,616,877,725]) (C [36,318,614,231,170,452,83])) (C [243,616,877,725,335,456,752]))))),
  (28194824753248, (D 868 (D 720 (D 452 (D 78 (C [78,752,243,868,590,95,720]) (C [36,318,614,231,170,452,83])) (C [95,720,456,752,243,868,590])) (D 452 (D 78 (C [335,78,752,243,868,590,725]) (C [36,318,614,231,170,452,83])) (C [243,868,590,725,335,456,752]))) (D 720 (D 452 (D 78 (C [78,752,243,616,877,95,720]) (C [36,318,614,231,170,452,83])) (C [95,720,456,752,243,616,877])) (D 452 (D 78 (C [335,78,752,243,616,877,725]) (C [36,318,614,231,170,452,83])) (C [243,616,877,725,335,456,752]))))),
  (30393848008800, (D 720 (D 743 (C [95,720,743,122,243,868,590]) (D 452 (D 78 (C [78,752,243,868,590,95,720]) (C [36,318,614,231,170,452,83])) (C [95,720,456,752,243,868,590]))) (D 743 (C [122,243,868,590,725,335,743]) (D 452 (D 78 (C [335,78,752,243,868,590,725]) (C [36,318,614,231,170,452,83])) (C [243,868,590,725,335,456,752]))))),
  (28265691713632, (D 226 (D 78 (D 994 (C [226,739,335,78,752,243,994]) (D 999 (C [226,739,335,78,752,999,483]) (C [739,335,78,752,243,616,1003]))) (C [36,318,600,217,226,739,83])) (D 868 (D 78 (D 994 (C [78,752,243,994,856,739,335]) (D 999 (C [78,752,999,231,856,739,335]) (C [1003,739,335,78,752,243,616]))) (D 452 (C [36,318,600,217,170,452,83]) (D 994 (C [83,456,752,243,994,856,739]) (D 999 (C [83,456,752,999,231,856,739]) (C [36,318,600,868,1003,739,83]))))) (D 78 (D 994 (C [78,752,243,994,856,739,335]) (D 999 (C [78,752,999,231,856,739,335]) (C [78,752,243,616,1003,739,335]))) (D 452 (C [36,318,600,217,170,452,83]) (D 994 (C [83,456,752,243,994,856,739]) (D 999 (C [83,456,752,999,231,856,739]) (C [83,456,752,243,616,1003,739])))))))),
  (30464714969184, (D 226 (D 78 (D 577 (C [600,217,226,739,335,78,577]) (D 994 (D 743 (C [226,739,335,743,122,243,994]) (C [226,739,335,78,752,243,994])) (D 743 (C [226,739,335,743,122,999,483]) (C [226,739,335,78,752,999,483])))) (C [36,318,600,217,226,739,83])) (D 994 (D 743 (C [122,243,994,856,739,335,743]) (D 78 (C [78,752,243,994,856,739,335]) (D 452 (C [36,318,600,217,170,452,83]) (C [83,456,752,243,994,856,739])))) (D 743 (C [122,999,231,856,739,335,743]) (D 78 (C [78,752,999,231,856,739,335]) (D 452 (C [36,318,600,217,170,452,83]) (C [83,456,752,999,231,856,739]))))))),
  (29295443677280, (D 718 (D 93 (C [454,750,997,376,875,93,718]) (D 466 (C [36,318,614,231,170,466,97]) (C [454,750,997,376,875,471,718]))) (D 723 (C [81,454,750,997,376,875,723]) (D 93 (C [750,997,376,875,93,214,727]) (D 466 (C [36,318,614,231,170,466,97]) (C [750,997,376,875,471,214,727]))))))
]

private theorem pass21 : block21.all approved = true := by decide +kernel

private def block22 : List (Nat × Cert) := [
  (29399596634208, (D 619 (D 198 (C [600,217,198,81,454,750,619]) (D 732 (D 1001 (C [202,750,619,376,1001,107,732]) (C [202,750,619,1006,350,107,732])) (D 1001 (C [81,202,750,619,376,1001,737]) (C [81,202,750,619,1006,350,737])))) (D 732 (D 1001 (C [1001,107,732,454,750,871,376]) (C [454,750,871,1006,350,107,732])) (D 1001 (C [1001,737,81,454,750,871,376]) (C [81,454,750,871,1006,350,737]))))),
  (29468316110944, (D 997 (C [81,454,750,997,229,602,737]) (D 1001 (C [81,454,750,871,376,1001,737]) (C [81,454,750,871,1006,602,737])))),
  (30393915117664, (D 716 (C [122,243,868,716,200,335,743]) (D 720 (C [95,720,743,122,243,868,590]) (C [122,243,868,590,725,335,743])))),
  (30464782078048, (D 730 (D 994 (C [122,243,994,730,200,335,743]) (C [122,999,483,730,200,335,743])) (D 994 (C [122,243,994,856,739,335,743]) (C [122,999,483,856,739,335,743])))),
  (30533501554784, (D 994 (C [730,200,335,743,122,243,994]) (D 999 (C [483,730,200,335,743,122,999]) (C [110,483,730,200,335,743,1004])))),
  (24719023902816, (D 605 (C [628,497,744,1005,363,862,605]) (D 610 (C [66,628,497,744,1005,363,610]) (C [66,628,497,744,1005,615,582])))),
  (24787743379552, (D 240 (D 309 (D 591 (D 610 (D 996 (C [66,628,497,996,228,363,610]) (C [66,628,497,240,1005,363,610])) (D 996 (C [66,628,497,996,228,615,309]) (C [66,628,497,240,1005,615,309]))) (D 875 (D 610 (D 996 (C [66,628,497,996,228,363,610]) (C [66,628,497,240,1005,363,610])) (D 996 (C [66,628,497,996,228,615,309]) (C [66,628,497,240,1005,615,309]))) (C [66,628,497,240,879,601,309]))) (D 875 (D 591 (D 610 (D 996 (C [628,497,996,228,363,610,66]) (C [628,497,240,1005,363,610,66])) (D 996 (C [628,497,996,228,615,582,66]) (C [628,497,240,1005,615,582,66]))) (D 610 (D 996 (C [628,497,996,228,363,610,66]) (C [628,497,240,1005,363,610,66])) (D 996 (C [628,497,996,228,615,582,66]) (C [628,497,240,1005,615,582,66])))) (C [36,318,628,497,240,879,97]))) (D 309 (D 591 (D 610 (D 996 (C [66,628,245,996,228,363,610]) (C [66,628,245,744,1005,363,610])) (D 996 (C [66,628,245,996,228,615,309]) (C [66,628,245,744,1005,615,309]))) (C [66,628,245,170,466,601,309])) (C [36,318,628,245,170,466,97])))),
  (26986766635104, (D 619 (D 610 (C [124,497,996,228,363,610,619]) (C [124,497,996,228,615,582,619])) (D 610 (C [66,628,497,996,228,363,610]) (C [66,628,497,996,228,615,582])))),
  (24856462856288, (D 996 (C [66,628,497,996,228,615,582]) (D 1001 (C [66,628,1001,863,228,615,582]) (C [66,628,497,744,1005,615,582])))),
  (27055486111840, (D 619 (D 996 (C [124,497,996,228,615,582,619]) (C [124,1001,863,228,615,582,619])) (D 996 (C [66,628,497,996,228,615,582]) (C [66,628,1001,863,228,615,582])))),
  (29254509367392, (D 619 (C [228,615,582,619,376,1001,863]) (D 624 (C [228,615,624,745,376,1001,863]) (C [66,628,1001,863,228,615,582])))),
  (24893003632736, (D 591 (C [628,497,996,879,349,722,591]) (D 596 (C [66,628,497,996,879,349,596]) (D 309 (C [66,628,497,996,879,601,309]) (D 610 (C [628,497,996,879,601,610,66]) (C [36,318,614,231,170,452,83])))))),
  (24895151116384, (D 240 (D 870 (D 596 (C [66,628,497,870,214,349,596]) (D 309 (C [66,628,497,870,214,601,309]) (D 610 (C [628,497,870,214,601,610,66]) (C [36,318,614,231,170,452,83])))) (D 596 (C [66,628,497,240,879,349,596]) (D 309 (C [66,628,497,240,879,601,309]) (D 610 (C [628,497,240,879,601,610,66]) (C [36,318,614,231,170,452,83]))))) (D 309 (D 577 (D 870 (D 596 (C [66,628,245,870,214,349,596]) (C [66,628,245,870,214,601,309])) (D 596 (C [66,628,245,996,879,349,596]) (C [66,628,245,996,879,601,309]))) (C [66,628,245,170,452,587,309])) (C [36,318,628,245,170,452,83])))),
  (27094174371936, (D 619 (D 596 (C [124,497,870,214,349,596,619]) (D 610 (C [124,497,870,214,601,610,619]) (D 309 (C [124,497,870,214,601,309,619]) (C [36,318,614,231,170,452,83])))) (D 596 (C [66,628,497,870,214,349,596]) (D 610 (C [66,628,497,870,214,601,610]) (D 309 (C [66,628,497,870,214,601,309]) (C [36,318,614,231,170,452,83])))))),
  (24897298600032, (D 240 (D 466 (D 309 (D 870 (C [66,628,497,870,214,601,309]) (D 875 (C [66,628,875,723,214,601,309]) (C [66,628,497,240,879,601,309]))) (D 610 (D 870 (C [628,497,870,214,601,610,66]) (D 875 (C [628,875,723,214,601,610,66]) (C [628,497,240,879,601,610,66]))) (C [36,318,614,231,170,452,83]))) (D 309 (D 870 (C [66,628,497,870,214,601,309]) (D 875 (C [66,628,875,471,214,601,309]) (C [66,628,497,240,879,601,309]))) (D 610 (D 870 (C [628,497,870,214,601,610,66]) (D 875 (C [628,875,471,214,601,610,66]) (C [628,497,240,879,601,610,66]))) (C [36,318,614,231,170,452,83])))) (D 309 (D 870 (C [66,628,245,870,214,601,309]) (D 875 (C [66,628,875,723,214,601,309]) (C [66,628,245,996,879,601,309]))) (C [36,318,628,245,170,452,83])))),
  (27096321855584, (D 870 (D 466 (D 619 (D 610 (C [124,497,870,214,601,610,619]) (D 309 (C [66,614,231,170,466,601,309]) (C [36,318,614,231,170,452,83]))) (D 610 (C [66,628,497,870,214,601,610]) (D 309 (C [66,614,231,170,466,601,309]) (C [36,318,614,231,170,452,83])))) (D 619 (D 610 (C [124,497,870,214,601,610,619]) (D 309 (C [124,497,870,214,601,309,619]) (C [36,318,614,231,170,452,83]))) (D 610 (C [66,628,497,870,214,601,610]) (D 309 (C [66,628,497,870,214,601,309]) (C [36,318,614,231,170,452,83]))))) (D 466 (D 619 (D 610 (C [124,875,723,214,601,610,619]) (D 309 (C [66,614,231,170,466,601,309]) (C [36,318,614,231,170,452,83]))) (D 610 (C [66,628,875,723,214,601,610]) (D 309 (C [66,614,231,170,466,601,309]) (C [36,318,614,231,170,452,83])))) (D 619 (D 610 (C [124,875,471,214,601,610,619]) (D 309 (C [124,875,471,214,601,309,619]) (C [36,318,614,231,170,452,83]))) (D 309 (C [66,628,875,471,214,601,309]) (C [36,318,628,875,471,452,83]))))))
]

private theorem pass22 : block22.all approved = true := by decide +kernel

private def block23 : List (Nat × Cert) := [
  (29295345111136, (D 619 (D 610 (C [214,601,610,619,376,875,723]) (D 309 (C [214,601,309,619,376,875,723]) (C [36,318,614,231,170,452,83]))) (D 624 (C [214,601,624,997,376,875,723]) (D 610 (C [66,628,875,723,214,601,610]) (D 309 (C [66,628,875,723,214,601,309]) (C [36,318,614,231,170,452,83])))))),
  (25784176840800, (D 603 (C [121,998,230,603,185,621,364]) (D 608 (C [121,998,608,442,185,621,364]) (C [121,998,230,729,612,621,364])))),
  (25852896317536, (D 580 (D 742 (D 603 (D 998 (C [482,603,185,621,364,121,998]) (C [109,482,603,185,621,364,1003])) (D 998 (C [608,442,185,621,364,121,998]) (C [109,608,442,185,621,364,1003]))) (C [121,746,580,442,185,621,364])) (D 603 (D 998 (C [482,603,185,621,364,121,998]) (C [109,482,603,185,621,364,1003])) (D 998 (C [608,442,185,621,364,121,998]) (C [109,608,442,185,621,364,1003]))))),
  (28051919573088, (D 603 (D 621 (C [109,482,603,185,621,742,1003]) (C [109,482,603,626,243,742,1003])) (D 621 (C [109,608,442,185,621,742,1003]) (C [109,608,442,626,243,742,1003])))),
  (25921615794272, (D 994 (C [109,608,442,185,621,994,730]) (D 998 (C [608,442,185,621,364,121,998]) (C [109,608,442,185,621,364,1003])))),
  (28120639049824, (D 621 (D 994 (C [109,608,442,185,621,994,730]) (C [109,608,442,185,621,742,1003])) (D 994 (C [109,608,442,626,243,994,730]) (C [109,608,442,626,243,742,1003])))),
  (30319662305376, (D 617 (C [109,608,617,122,243,994,730]) (D 621 (C [109,608,442,185,621,994,730]) (C [109,608,442,626,243,994,730])))),
  (25991442567264, (D 589 (C [121,872,216,589,185,621,364]) (D 594 (C [121,872,594,442,185,621,364]) (C [121,872,216,862,598,621,364])))),
  (25993590050912, (D 589 (D 872 (C [468,589,185,621,364,121,872]) (C [95,468,589,185,621,364,877])) (D 872 (C [594,442,185,621,364,121,872]) (C [95,594,442,185,621,364,877])))),
  (28192613306464, (D 589 (D 621 (D 364 (C [95,468,589,185,621,364,877]) (D 994 (C [994,877,95,468,589,185,621]) (C [36,374,999,231,170,452,83]))) (D 364 (C [95,468,589,626,243,364,877]) (D 994 (C [243,994,877,95,468,589,626]) (C [36,374,999,231,170,452,83])))) (D 621 (D 364 (C [95,594,442,185,621,364,877]) (D 994 (C [994,877,95,594,442,185,621]) (C [36,374,999,231,170,452,83]))) (D 364 (C [95,594,442,626,243,364,877]) (D 994 (C [243,994,877,95,594,442,626]) (C [36,374,999,231,170,452,83])))))),
  (25995737534560, (D 868 (C [95,594,442,185,621,868,863]) (D 872 (C [594,442,185,621,364,121,872]) (C [95,594,442,185,621,364,877])))),
  (28194760790112, (D 621 (D 868 (C [95,594,442,185,621,868,863]) (D 364 (C [95,594,442,185,621,364,877]) (D 994 (C [994,877,95,594,442,185,621]) (C [36,374,999,231,170,452,83])))) (D 868 (C [95,594,442,626,243,868,863]) (D 364 (C [95,594,442,626,243,364,877]) (D 994 (C [243,994,877,95,594,442,626]) (C [36,374,999,231,170,452,83])))))),
  (30393784045664, (D 617 (C [95,594,617,122,243,868,863]) (D 621 (C [95,594,442,185,621,868,863]) (C [95,594,442,626,243,868,863])))),
  (26987876028512, (D 858 (C [124,497,996,858,216,589,871]) (D 862 (C [124,497,996,228,363,862,871]) (C [124,497,996,228,867,589,871])))),
  (27056595505248, (D 996 (D 858 (C [124,497,996,858,216,589,871]) (C [124,497,996,228,867,589,871])) (D 858 (C [124,1001,737,858,216,589,871]) (C [124,1001,737,228,867,589,871])))),
  (29255618760800, (D 480 (D 858 (D 871 (C [216,589,871,376,1001,737,858]) (C [216,876,619,376,1001,737,858])) (D 871 (C [867,589,871,376,1001,737,228]) (C [867,876,619,376,1001,737,228]))) (D 120 (C [83,120,619,376,1001,485,452]) (D 858 (D 871 (C [124,1001,485,858,216,589,871]) (C [124,1001,485,858,216,876,619])) (D 871 (C [124,1001,485,228,867,589,871]) (C [124,1001,485,228,867,876,619]))))))
]

private theorem pass23 : block23.all approved = true := by decide +kernel

private def block24 : List (Nat × Cert) := [
  (27194034458720, (D 996 (C [858,216,589,871,124,497,996]) (D 1001 (C [107,858,216,589,871,124,1001]) (C [107,858,216,589,871,1006,350])))),
  (29393057714272, (D 871 (D 1001 (C [107,858,216,589,871,376,1001]) (C [107,858,216,589,871,1006,350])) (D 1001 (C [107,858,216,876,619,376,1001]) (C [107,858,216,876,619,1006,350])))),
  (28054101659744, (D 855 (C [109,482,855,878,243,616,1003]) (D 860 (C [109,860,722,878,243,616,1003]) (C [243,616,1003,865,349,722,878])))),
  (28122821136480, (D 92 (D 495 (D 860 (D 994 (C [92,878,243,994,604,109,860]) (C [92,878,243,616,1003,109,860])) (D 994 (C [92,878,243,994,604,865,349]) (C [92,878,243,616,1003,865,349]))) (C [83,92,878,243,616,499,452])) (D 860 (D 994 (C [722,878,243,994,604,109,860]) (C [722,878,243,616,1003,109,860])) (D 994 (C [97,722,878,243,994,604,865]) (C [97,722,878,243,616,1003,865]))))),
  (30321844392032, (D 869 (D 860 (C [109,860,869,122,243,994,604]) (C [122,243,994,604,865,349,869])) (D 860 (C [109,860,722,878,243,994,604]) (C [243,994,604,865,349,722,878])))),
  (28260260089952, (D 994 (C [243,994,604,865,349,722,878]) (D 999 (C [349,722,878,999,483,604,865]) (C [243,616,1003,865,349,722,878])))),
  (30459283345504, (D 869 (D 994 (C [122,243,994,604,865,349,869]) (C [122,999,483,604,865,349,869])) (D 994 (C [243,994,604,865,349,722,878]) (C [999,483,604,865,349,722,878])))),
  (29257766244448, (D 858 (C [468,876,619,376,1001,737,858]) (D 863 (C [95,468,876,619,376,1001,863]) (C [876,619,376,1001,737,228,867])))),
  (29395205197920, (D 720 (D 241 (D 858 (D 1001 (C [468,876,241,376,1001,107,858]) (C [468,876,241,1006,350,107,858])) (D 1001 (C [95,468,876,241,376,1001,863]) (C [95,468,876,241,1006,350,863]))) (C [876,619,376,245,170,452,720])) (D 858 (D 1001 (C [468,876,619,376,1001,107,858]) (C [468,876,619,1006,350,107,858])) (D 1001 (C [95,468,876,619,376,1001,863]) (C [95,468,876,619,1006,350,863]))))),
  (29463924674656, (D 997 (C [95,468,876,997,229,602,863]) (D 1001 (C [95,468,876,619,376,1001,863]) (C [95,468,876,619,1006,602,863])))),
  (30323991875680, (D 856 (C [122,243,994,856,214,349,869]) (D 860 (C [109,860,869,122,243,994,604]) (C [122,243,994,604,865,349,869])))),
  (30461430829152, (D 994 (D 856 (C [122,243,994,856,214,349,869]) (C [122,243,994,604,865,349,869])) (D 856 (C [122,999,483,856,214,349,869]) (C [122,999,483,604,865,349,869])))),
  (30530150305888, (D 994 (C [856,214,349,869,122,243,994]) (D 999 (C [483,856,214,349,869,122,999]) (C [110,483,856,214,349,869,1004])))),
  (27094211072096, (D 718 (C [124,497,870,718,202,736,745]) (D 722 (C [124,497,870,214,349,722,745]) (C [124,497,870,214,727,736,745])))),
  (27096358555744, (D 870 (D 718 (C [124,497,870,718,202,736,745]) (C [124,497,870,214,727,736,745])) (D 718 (C [124,875,597,718,202,736,745]) (C [124,875,597,214,727,736,745])))),
  (29295381811296, (D 466 (D 718 (D 745 (C [202,736,745,376,875,597,718]) (C [202,750,997,376,875,597,718])) (D 745 (C [727,736,745,376,875,597,214]) (C [727,750,997,376,875,597,214]))) (D 120 (C [69,120,997,376,875,471,438]) (D 718 (D 745 (C [124,875,471,718,202,736,745]) (C [124,875,471,718,202,750,997])) (D 745 (C [124,875,471,214,727,736,745]) (C [124,875,471,214,727,750,997]))))))
]

private theorem pass24 : block24.all approved = true := by decide +kernel

private def block25 : List (Nat × Cert) := [
  (27200511512672, (D 996 (C [732,202,722,745,124,497,996]) (D 1001 (C [107,732,202,722,745,124,1001]) (C [107,732,202,722,745,1006,350])))),
  (29399534768224, (D 745 (D 1001 (C [107,732,202,722,745,376,1001]) (C [107,732,202,722,745,1006,350])) (D 1001 (C [107,732,202,750,871,376,1001]) (C [107,732,202,750,871,1006,350])))),
  (28192682512480, (D 78 (D 994 (D 715 (C [752,243,994,877,95,468,715]) (D 720 (C [78,752,243,994,877,95,720]) (C [78,752,243,994,877,725,335]))) (C [69,78,752,999,231,170,438])) (D 594 (D 364 (D 715 (C [752,243,364,877,95,468,715]) (D 720 (C [582,752,243,364,877,95,720]) (C [83,582,752,243,364,877,725]))) (D 994 (D 715 (C [243,994,877,95,468,715,752]) (D 720 (C [243,994,877,95,720,582,752]) (C [36,374,243,994,877,725,83]))) (C [36,374,999,231,170,438,69]))) (D 364 (D 715 (C [752,243,364,877,95,468,715]) (D 720 (C [582,752,243,364,877,95,720]) (C [83,582,752,243,364,877,725]))) (D 994 (C [36,374,243,994,877,599,69]) (C [36,374,999,231,170,438,69])))))),
  (28194829996128, (D 78 (D 994 (D 495 (D 720 (D 868 (C [78,752,243,868,863,95,720]) (C [78,752,243,994,877,95,720])) (D 868 (C [78,752,243,868,863,725,335]) (C [78,752,243,994,877,725,335]))) (C [69,78,752,243,994,499,438])) (C [69,78,752,999,231,170,438])) (D 720 (D 868 (C [582,752,243,868,863,95,720]) (D 364 (C [582,752,243,364,877,95,720]) (D 994 (C [243,994,877,95,720,582,752]) (C [36,374,999,231,170,438,69])))) (D 868 (C [83,582,752,243,868,863,725]) (D 364 (C [83,582,752,243,364,877,725]) (D 994 (C [36,374,243,994,877,725,83]) (C [36,374,999,231,170,438,69]))))))),
  (30393853251680, (D 743 (D 720 (C [95,720,743,122,243,868,863]) (C [122,243,868,863,725,335,743])) (D 720 (C [95,720,582,752,243,868,863]) (C [243,868,863,725,335,582,752])))),
  (28265696956512, (D 994 (C [243,994,856,739,335,582,752]) (D 999 (C [335,582,752,999,483,856,739]) (D 364 (C [243,364,1003,739,335,582,752]) (D 868 (C [243,868,1003,739,335,582,752]) (C [36,374,873,217,170,438,69])))))),
  (30464720212064, (D 743 (D 994 (C [122,243,994,856,739,335,743]) (C [122,999,483,856,739,335,743])) (D 994 (C [243,994,856,739,335,582,752]) (C [999,483,856,739,335,582,752])))),
  (29295448920160, (D 718 (C [454,750,997,376,875,597,718]) (D 723 (C [81,454,750,997,376,875,723]) (C [750,997,376,875,597,214,727])))),
  (29399601877088, (D 580 (D 241 (D 732 (D 1001 (C [454,750,241,376,1001,107,732]) (C [454,750,241,1006,350,107,732])) (D 1001 (C [81,454,750,241,376,1001,737]) (C [81,454,750,241,1006,350,737]))) (C [750,871,376,245,170,438,580])) (D 732 (D 1001 (C [454,750,871,376,1001,107,732]) (C [454,750,871,1006,350,107,732])) (D 1001 (C [81,454,750,871,376,1001,737]) (C [81,454,750,871,1006,350,737]))))),
  (29468321353824, (D 997 (D 350 (C [81,454,750,997,229,350,737]) (D 854 (C [229,854,737,81,454,750,997]) (C [36,360,859,217,170,438,69]))) (D 1001 (C [81,454,750,871,376,1001,737]) (D 350 (C [81,454,750,871,1006,350,737]) (D 854 (C [854,737,81,454,750,871,1006]) (C [36,360,859,217,170,438,69])))))),
  (30393920360544, (D 716 (C [122,243,868,716,200,335,743]) (D 720 (C [95,720,743,122,243,868,863]) (C [122,243,868,863,725,335,743])))),
  (30464787320928, (D 994 (D 730 (C [122,243,994,730,200,335,743]) (C [122,243,994,856,739,335,743])) (D 730 (C [122,999,483,730,200,335,743]) (C [122,999,483,856,739,335,743])))),
  (30533506797664, (D 994 (C [730,200,335,743,122,243,994]) (D 999 (C [483,730,200,335,743,122,999]) (C [110,483,730,200,335,743,1004])))),
  (24892901953632, (D 717 (C [754,623,996,879,349,596,717]) (D 722 (C [80,754,623,996,879,349,722]) (C [80,754,623,996,879,727,449])))),
  (24895049437280, (D 722 (D 870 (C [80,754,623,870,214,349,722]) (C [80,754,623,996,879,349,722])) (D 870 (C [80,754,623,870,214,727,449]) (C [80,754,623,996,879,727,449])))),
  (27094072692832, (D 722 (D 745 (C [124,623,870,214,349,722,745]) (C [80,754,623,870,214,349,722])) (D 745 (C [124,623,870,214,727,449,745]) (C [80,754,623,870,214,727,449]))))
]

private theorem pass25 : block25.all approved = true := by decide +kernel

private def block26 : List (Nat × Cert) := [
  (24897196920928, (D 870 (C [80,754,623,870,214,727,449]) (D 875 (C [80,754,875,597,214,727,449]) (C [80,754,623,996,879,727,449])))),
  (27096220176480, (D 323 (D 861 (C [304,488,861,597,214,727,323]) (D 745 (D 870 (C [124,623,870,214,727,323,745]) (C [124,875,597,214,727,323,745])) (D 870 (C [80,754,623,870,214,727,323]) (C [80,754,875,597,214,727,323])))) (D 745 (D 870 (C [124,623,870,214,727,449,745]) (C [124,875,597,214,727,449,745])) (D 870 (C [754,623,870,214,727,449,80]) (C [754,875,597,214,727,449,80]))))),
  (29295243432032, (D 745 (C [214,727,449,745,376,875,597]) (D 750 (C [214,727,750,997,376,875,597]) (C [80,754,875,597,214,727,449])))),
  (25991373394016, (D 715 (C [121,872,216,715,199,747,364]) (D 720 (C [121,872,720,582,199,747,364]) (C [121,872,216,463,724,747,364])))),
  (25993520877664, (D 715 (D 872 (C [594,715,199,747,364,121,872]) (C [95,594,715,199,747,364,877])) (D 872 (C [720,582,199,747,364,121,872]) (C [95,720,582,199,747,364,877])))),
  (28192544133216, (D 715 (D 747 (C [95,594,715,199,747,490,877]) (C [95,594,715,752,243,490,877])) (D 747 (C [95,720,582,199,747,490,877]) (C [95,720,582,752,243,490,877])))),
  (25995668361312, (D 868 (C [95,720,582,199,747,868,464]) (D 872 (C [720,582,199,747,364,121,872]) (C [95,720,582,199,747,364,877])))),
  (28194691616864, (D 868 (D 747 (C [95,720,582,199,747,868,464]) (C [95,720,582,752,243,868,464])) (D 747 (C [95,720,582,199,747,490,877]) (C [95,720,582,752,243,490,877])))),
  (30393714872416, (D 743 (C [95,720,743,122,243,868,464]) (D 747 (C [95,720,582,199,747,868,464]) (C [95,720,582,752,243,868,464])))),
  (27094206910560, (D 718 (C [124,623,870,718,202,449,745]) (D 722 (C [124,623,870,214,349,722,745]) (C [124,623,870,214,727,449,745])))),
  (27096354394208, (D 718 (D 870 (C [124,623,870,718,202,449,745]) (C [124,875,597,718,202,449,745])) (D 870 (C [124,623,870,214,727,449,745]) (C [124,875,597,214,727,449,745])))),
  (29295377649760, (D 493 (D 718 (D 745 (C [202,449,745,376,875,597,718]) (C [202,750,493,376,875,597,718])) (D 745 (C [449,745,376,875,597,214,727]) (C [750,493,376,875,597,214,727]))) (D 93 (D 718 (D 745 (C [875,93,718,202,449,745,376]) (C [875,93,718,202,750,997,376])) (D 745 (C [875,93,214,727,449,745,376]) (C [875,93,214,727,750,997,376]))) (C [36,304,502,875,597,214,97])))),
  (27200507351136, (D 996 (C [732,202,449,745,124,623,996]) (D 1001 (C [107,732,202,449,745,124,1001]) (C [107,732,202,449,745,1006,350])))),
  (29399530606688, (D 580 (D 607 (D 745 (D 1001 (C [107,732,202,449,745,376,1001]) (C [107,732,202,449,745,1006,350])) (D 1001 (C [107,732,202,750,871,376,1001]) (C [107,732,202,750,871,1006,350]))) (D 745 (D 1001 (C [107,732,202,449,745,376,1001]) (C [107,732,202,449,745,1006,350])) (D 1001 (C [107,732,202,750,871,376,1001]) (C [107,732,202,750,871,1006,350])))) (D 607 (C [107,732,202,449,584,607,350]) (D 745 (D 1001 (C [107,732,202,449,745,376,1001]) (C [107,732,202,449,745,1006,350])) (D 1001 (C [107,732,202,750,871,376,1001]) (C [107,732,202,750,871,1006,350])))))),
  (28192678350944, (D 715 (C [95,594,715,752,243,490,877]) (D 720 (C [95,720,582,752,243,490,877]) (C [243,490,877,725,335,582,752])))),
  (28194825834592, (D 720 (D 868 (C [95,720,582,752,243,868,464]) (C [95,720,582,752,243,490,877])) (D 868 (C [243,868,464,725,335,582,752]) (C [243,490,877,725,335,582,752]))))
]

private theorem pass26 : block26.all approved = true := by decide +kernel

private def block27 : List (Nat × Cert) := [
  (30393849090144, (D 720 (D 743 (C [95,720,743,122,243,868,464]) (C [95,720,582,752,243,868,464])) (D 743 (C [122,243,868,464,725,335,743]) (C [243,868,464,725,335,582,752])))),
  (28265692794976, (D 994 (C [243,994,856,739,335,582,752]) (D 999 (C [335,582,752,999,609,856,739]) (C [243,490,1003,739,335,582,752])))),
  (30464716050528, (D 78 (D 226 (D 451 (C [474,217,226,739,335,78,451]) (D 478 (D 743 (D 994 (C [226,739,335,743,122,243,994]) (C [226,739,335,743,122,999,609])) (D 994 (C [226,739,335,78,752,243,994]) (C [226,739,335,78,752,999,609]))) (D 743 (D 994 (C [226,739,335,743,122,243,994]) (C [226,739,335,743,122,999,609])) (D 994 (C [226,739,335,78,752,243,994]) (C [226,739,335,78,752,999,609]))))) (D 451 (D 478 (D 743 (D 994 (C [122,243,994,478,739,335,743]) (C [122,999,231,478,739,335,743])) (D 994 (C [78,752,243,994,478,739,335]) (C [78,752,999,231,478,739,335]))) (C [488,231,856,739,335,78,451])) (D 478 (D 743 (D 994 (C [122,243,994,478,739,335,743]) (C [122,999,231,478,739,335,743])) (D 994 (C [78,752,243,994,478,739,335]) (C [78,752,999,231,478,739,335]))) (D 743 (D 994 (C [856,739,335,743,122,243,994]) (C [231,856,739,335,743,122,999])) (D 994 (C [856,739,335,78,752,243,994]) (C [231,856,739,335,78,752,999])))))) (D 226 (C [36,304,474,217,226,739,83]) (D 478 (D 451 (D 743 (D 994 (C [83,743,122,243,994,478,739]) (C [83,743,122,999,231,478,739])) (D 994 (C [83,582,752,243,994,478,739]) (C [83,582,752,999,231,478,739]))) (D 743 (D 994 (C [83,743,122,243,994,478,739]) (C [83,743,122,999,231,478,739])) (D 994 (C [83,582,752,243,994,478,739]) (C [83,582,752,999,231,478,739])))) (C [36,304,488,231,856,739,83]))))),
  (29295444758624, (D 718 (C [580,750,997,376,875,597,718]) (D 723 (C [81,580,750,997,376,875,723]) (C [750,997,376,875,597,214,727])))),
  (29399597715552, (D 493 (D 198 (C [474,217,198,81,580,750,493]) (D 732 (D 1001 (C [202,750,493,376,1001,107,732]) (C [202,750,493,1006,350,107,732])) (D 1001 (C [81,202,750,493,376,1001,737]) (C [81,202,750,493,1006,350,737])))) (D 732 (D 1001 (C [1001,107,732,580,750,871,376]) (C [580,750,871,1006,350,107,732])) (D 1001 (C [1001,737,81,580,750,871,376]) (C [81,580,750,871,1006,350,737]))))),
  (29468317192288, (D 997 (C [81,580,750,997,229,476,737]) (D 1001 (C [81,580,750,871,376,1001,737]) (C [81,580,750,871,1006,476,737])))),
  (30393916199008, (D 716 (C [122,243,868,716,200,335,743]) (D 720 (C [95,720,743,122,243,868,464]) (C [122,243,868,464,725,335,743])))),
  (30464783159392, (D 730 (D 994 (C [122,243,994,730,200,335,743]) (C [122,999,609,730,200,335,743])) (D 994 (C [122,243,994,856,739,335,743]) (C [122,999,609,856,739,335,743])))),
  (30533502636128, (D 994 (C [730,200,335,743,122,243,994]) (D 999 (C [609,730,200,335,743,122,999]) (C [110,609,730,200,335,743,1004])))),
  (24893003665504, (D 92 (D 309 (D 240 (D 465 (C [488,231,240,879,349,92,465]) (D 749 (D 591 (C [240,879,349,92,591,628,749]) (D 596 (C [240,879,349,596,66,628,749]) (C [240,879,601,309,66,628,749]))) (C [36,304,488,231,240,753,83]))) (D 591 (C [628,245,996,879,349,92,591]) (D 596 (C [66,628,245,996,879,349,596]) (C [66,628,245,996,879,601,309])))) (D 240 (D 465 (C [488,231,240,879,349,92,465]) (D 749 (D 591 (C [240,879,349,92,591,628,749]) (D 596 (C [240,879,349,596,66,628,749]) (C [240,879,601,435,66,628,749]))) (C [36,304,488,231,240,753,83]))) (D 591 (C [628,245,996,879,349,92,591]) (D 596 (C [628,245,996,879,349,596,66]) (C [628,245,996,879,601,435,66]))))) (D 240 (C [36,304,488,231,240,879,97]) (D 591 (C [628,245,996,879,97,722,591]) (D 596 (C [66,628,245,996,879,97,596]) (C [66,628,245,996,879,601,435])))))),
  (24895151149152, (D 596 (D 309 (D 870 (D 749 (C [66,628,749,870,214,349,596]) (D 240 (C [36,304,488,231,240,753,83]) (C [66,628,245,870,214,349,596]))) (D 749 (C [66,628,749,996,879,349,596]) (D 240 (C [36,304,488,231,240,753,83]) (C [66,628,245,996,879,349,596])))) (D 870 (D 749 (C [628,749,870,214,349,596,66]) (D 240 (C [36,304,488,231,240,753,83]) (C [628,245,870,214,349,596,66]))) (D 749 (C [628,749,996,879,349,596,66]) (D 240 (C [36,304,488,231,240,753,83]) (C [36,318,628,245,996,753,83]))))) (D 309 (D 870 (D 749 (C [66,628,749,870,214,601,309]) (D 240 (C [36,304,488,231,240,753,83]) (C [66,628,245,870,214,601,309]))) (D 240 (C [304,488,231,240,879,601,309]) (C [66,628,245,996,879,601,309]))) (D 870 (D 749 (C [628,749,870,214,601,435,66]) (D 240 (C [36,304,488,231,240,753,83]) (C [628,245,870,214,601,435,66]))) (D 749 (C [628,749,996,879,601,435,66]) (D 240 (C [36,304,488,231,240,753,83]) (C [36,318,628,245,996,753,83]))))))),
  (27094174404704, (D 596 (D 619 (C [124,749,870,214,349,596,619]) (C [66,628,749,870,214,349,596])) (D 619 (C [124,749,870,214,601,435,619]) (C [66,628,749,870,214,601,435])))),
  (24897298632800, (D 870 (D 749 (C [66,628,749,870,214,601,435]) (D 240 (C [36,304,488,231,240,753,83]) (C [66,628,245,870,214,601,435]))) (D 875 (C [66,628,875,723,214,601,435]) (D 749 (C [66,628,749,996,879,601,435]) (D 240 (C [36,304,488,231,240,753,83]) (C [66,628,245,996,879,601,435])))))),
  (27096321888352, (D 309 (D 861 (C [304,488,861,723,214,601,309]) (D 619 (D 870 (C [124,749,870,214,601,309,619]) (C [124,875,723,214,601,309,619])) (D 870 (C [66,628,749,870,214,601,309]) (C [66,628,875,723,214,601,309])))) (D 619 (D 870 (C [124,749,870,214,601,435,619]) (C [124,875,723,214,601,435,619])) (D 870 (C [628,749,870,214,601,435,66]) (C [628,875,723,214,601,435,66]))))),
  (29295345143904, (D 619 (C [214,601,435,619,376,875,723]) (D 624 (C [214,601,624,997,376,875,723]) (C [66,628,875,723,214,601,435])))),
  (25991442600032, (D 589 (C [121,872,216,589,185,621,364]) (D 594 (C [121,872,594,575,185,621,364]) (C [121,872,216,463,598,621,364]))))
]

private theorem pass27 : block27.all approved = true := by decide +kernel

private def block28 : List (Nat × Cert) := [
  (25993590083680, (D 872 (D 589 (D 212 (D 720 (C [720,589,185,621,364,121,872]) (C [36,304,488,231,212,725,83])) (C [216,589,185,621,364,121,872])) (C [594,575,185,621,364,121,872])) (D 589 (D 212 (D 720 (C [95,720,589,185,621,364,877]) (C [36,304,488,231,212,725,83])) (C [95,216,589,185,621,364,877])) (C [95,594,575,185,621,364,877])))),
  (28192613339232, (D 621 (D 589 (D 212 (D 720 (C [95,720,589,185,621,490,877]) (C [36,304,488,231,212,725,83])) (C [95,216,589,185,621,490,877])) (C [95,594,575,185,621,490,877])) (D 589 (D 212 (D 720 (C [95,720,589,626,243,490,877]) (C [36,304,488,231,212,725,83])) (C [95,216,589,626,243,490,877])) (C [95,594,575,626,243,490,877])))),
  (25995737567328, (D 868 (C [95,594,575,185,621,868,464]) (D 872 (C [594,575,185,621,364,121,872]) (C [95,594,575,185,621,364,877])))),
  (28194760822880, (D 868 (D 621 (C [95,594,575,185,621,868,464]) (C [95,594,575,626,243,868,464])) (D 621 (C [95,594,575,185,621,490,877]) (C [95,594,575,626,243,490,877])))),
  (30393784078432, (D 617 (C [95,594,617,122,243,868,464]) (D 621 (C [95,594,575,185,621,868,464]) (C [95,594,575,626,243,868,464])))),
  (27094211104864, (D 718 (C [124,623,870,718,202,449,745]) (D 722 (C [124,623,870,214,349,722,745]) (C [124,623,870,214,727,449,745])))),
  (27096358588512, (D 718 (D 870 (C [124,623,870,718,202,449,745]) (C [124,875,597,718,202,449,745])) (D 870 (C [124,623,870,214,727,449,745]) (C [124,875,597,214,727,449,745])))),
  (29295381844064, (D 493 (D 718 (D 745 (C [202,449,745,376,875,597,718]) (C [202,750,493,376,875,597,718])) (D 745 (C [449,745,376,875,597,214,727]) (C [750,493,376,875,597,214,727]))) (D 93 (D 718 (D 745 (C [875,93,718,202,449,745,376]) (C [875,93,718,202,750,997,376])) (D 745 (C [875,93,214,727,449,745,376]) (C [875,93,214,727,750,997,376]))) (C [36,304,502,875,597,214,97])))),
  (27200511545440, (D 996 (C [732,202,449,745,124,623,996]) (D 1001 (C [107,732,202,449,745,124,1001]) (C [107,732,202,449,745,1006,350])))),
  (29399534800992, (D 1001 (D 745 (C [107,732,202,449,745,376,1001]) (C [107,732,202,750,871,376,1001])) (D 745 (C [107,732,202,449,745,1006,350]) (C [107,732,202,750,871,1006,350])))),
  (28192682545248, (D 715 (D 212 (D 594 (C [95,594,715,752,243,490,877]) (C [36,304,488,231,212,599,69])) (C [95,216,715,752,243,490,877])) (D 720 (C [95,720,582,752,243,490,877]) (C [243,490,877,725,335,582,752])))),
  (28194830028896, (D 720 (D 868 (C [95,720,582,752,243,868,464]) (C [95,720,582,752,243,490,877])) (D 868 (C [243,868,464,725,335,582,752]) (C [243,490,877,725,335,582,752])))),
  (30393853284448, (D 720 (D 743 (C [95,720,743,122,243,868,464]) (C [95,720,582,752,243,868,464])) (D 743 (C [122,243,868,464,725,335,743]) (C [243,868,464,725,335,582,752])))),
  (28265696989280, (D 994 (C [243,994,856,739,335,582,752]) (D 999 (D 226 (D 609 (C [226,739,335,582,752,999,609]) (C [36,304,474,217,226,613,69])) (C [231,856,739,335,582,752,999])) (C [243,490,1003,739,335,582,752])))),
  (30464720244832, (D 78 (D 743 (D 994 (C [122,243,994,856,739,335,743]) (D 226 (D 609 (C [226,739,335,743,122,999,609]) (C [36,304,474,217,226,613,69])) (C [122,999,231,856,739,335,743]))) (D 994 (C [78,752,243,994,856,739,335]) (D 226 (D 609 (C [226,739,335,78,752,999,609]) (C [36,304,474,217,226,613,69])) (C [78,752,999,231,856,739,335])))) (D 226 (C [36,304,474,217,226,739,83]) (D 478 (D 743 (D 994 (C [83,743,122,243,994,478,739]) (C [83,743,122,999,231,478,739])) (D 994 (C [83,582,752,243,994,478,739]) (C [83,582,752,999,231,478,739]))) (C [36,304,488,231,856,739,83]))))),
  (29295448952928, (D 718 (D 198 (D 580 (C [580,750,997,376,875,597,718]) (C [36,304,488,231,198,585,69])) (C [202,750,997,376,875,597,718])) (D 723 (D 198 (D 580 (C [81,580,750,997,376,875,723]) (C [36,304,488,231,198,585,69])) (C [81,202,750,997,376,875,723])) (C [727,750,997,376,875,597,214]))))
]

private theorem pass28 : block28.all approved = true := by decide +kernel

private def block29 : List (Nat × Cert) := [
  (29399601909856, (D 1001 (D 493 (D 732 (D 198 (D 580 (C [580,750,493,376,1001,107,732]) (C [36,304,474,217,198,585,69])) (C [202,750,493,376,1001,107,732])) (D 198 (D 580 (C [81,580,750,493,376,1001,737]) (C [36,304,474,217,198,585,69])) (C [81,202,750,493,376,1001,737]))) (D 732 (D 198 (D 580 (C [580,750,871,376,1001,107,732]) (C [36,304,474,217,198,585,69])) (C [1001,107,732,202,750,871,376])) (D 580 (C [1001,737,81,580,750,871,376]) (C [36,304,502,1001,737,585,69])))) (D 493 (D 732 (D 198 (D 580 (C [474,217,198,81,580,750,493]) (C [36,304,474,217,198,585,69])) (C [202,750,493,1006,350,107,732])) (D 198 (D 580 (C [474,217,198,81,580,750,493]) (C [36,304,474,217,198,585,69])) (C [81,202,750,493,1006,350,737]))) (D 732 (D 198 (D 580 (C [580,750,871,1006,350,107,732]) (C [36,304,474,217,198,585,69])) (C [202,750,871,1006,350,107,732])) (D 198 (D 580 (C [81,580,750,871,1006,350,737]) (C [36,304,474,217,198,585,69])) (C [81,202,750,871,1006,350,737])))))),
  (29468321386592, (D 493 (D 854 (D 580 (C [474,854,737,81,580,750,493]) (C [36,304,474,854,737,585,69])) (D 198 (D 580 (C [474,217,198,81,580,750,493]) (C [36,304,474,217,198,585,69])) (D 997 (C [81,202,750,997,229,476,737]) (D 1001 (C [81,202,750,493,376,1001,737]) (C [81,202,750,493,1006,476,737]))))) (D 854 (D 580 (D 997 (C [737,81,580,750,997,229,476]) (D 1001 (C [737,81,580,750,871,376,1001]) (C [737,81,580,750,871,1006,476]))) (C [36,304,474,854,737,585,69])) (D 198 (D 580 (D 997 (C [81,580,750,997,229,476,737]) (D 1001 (C [81,580,750,871,376,1001,737]) (C [81,580,750,871,1006,476,737]))) (C [36,304,474,217,198,585,69])) (D 997 (C [81,202,750,997,229,476,737]) (D 1001 (C [1001,737,81,202,750,871,376]) (C [81,202,750,871,1006,476,737]))))))),
  (30393920393312, (D 716 (C [122,243,868,716,200,335,743]) (D 720 (C [95,720,743,122,243,868,464]) (C [122,243,868,464,725,335,743])))),
  (30464787353696, (D 730 (D 994 (C [122,243,994,730,200,335,743]) (D 609 (C [122,999,609,730,200,335,743]) (D 226 (C [36,304,474,217,226,613,69]) (C [122,999,231,730,200,335,743])))) (D 994 (C [122,243,994,856,739,335,743]) (D 609 (C [122,999,609,856,739,335,743]) (D 226 (C [36,304,474,217,226,613,69]) (C [122,999,231,856,739,335,743])))))),
  (30533506830432, (D 994 (C [730,200,335,743,122,243,994]) (D 999 (C [609,730,200,335,743,122,999]) (C [110,609,730,200,335,743,1004])))),
  (24719023904864, (D 605 (C [628,497,744,1005,363,862,605]) (D 610 (C [66,628,497,744,1005,363,610]) (C [66,628,497,744,1005,615,309])))),
  (24787743381600, (D 591 (D 610 (D 996 (C [66,628,497,996,228,363,610]) (C [66,628,497,744,1005,363,610])) (D 996 (C [66,628,497,996,228,615,309]) (C [66,628,497,744,1005,615,309]))) (D 240 (D 875 (D 610 (D 996 (C [66,628,497,996,228,363,610]) (C [66,628,497,240,1005,363,610])) (D 996 (C [66,628,497,996,228,615,309]) (C [66,628,497,240,1005,615,309]))) (C [66,628,497,240,879,601,309])) (C [66,628,245,170,466,601,309])))),
  (26986766637152, (D 619 (D 610 (C [124,497,996,228,363,610,619]) (C [124,497,996,228,615,309,619])) (D 610 (C [66,628,497,996,228,363,610]) (C [66,628,497,996,228,615,309])))),
  (24856462858336, (D 996 (C [66,628,497,996,228,615,309]) (D 1001 (C [66,628,1001,863,228,615,309]) (C [66,628,497,744,1005,615,309])))),
  (27055486113888, (D 619 (D 996 (C [124,497,996,228,615,309,619]) (C [124,1001,863,228,615,309,619])) (D 996 (C [66,628,497,996,228,615,309]) (C [66,628,1001,863,228,615,309])))),
  (29254509369440, (D 619 (C [228,615,309,619,376,1001,863]) (D 624 (C [228,615,624,745,376,1001,863]) (C [66,628,1001,863,228,615,309])))),
  (24893003634784, (D 591 (C [628,497,996,879,349,722,591]) (D 596 (C [66,628,497,996,879,349,596]) (C [66,628,497,996,879,601,309])))),
  (24895151118432, (D 240 (D 596 (D 870 (C [66,628,497,870,214,349,596]) (C [66,628,497,240,879,349,596])) (D 870 (C [66,628,497,870,214,601,309]) (C [66,628,497,240,879,601,309]))) (D 577 (D 596 (D 870 (C [66,628,245,870,214,349,596]) (C [66,628,245,996,879,349,596])) (D 870 (C [66,628,245,870,214,601,309]) (C [66,628,245,996,879,601,309]))) (C [66,628,245,170,452,587,309])))),
  (27094174373984, (D 596 (D 619 (C [124,497,870,214,349,596,619]) (C [66,628,497,870,214,349,596])) (D 619 (C [124,497,870,214,601,309,619]) (C [66,628,497,870,214,601,309])))),
  (24897298602080, (D 870 (C [66,628,497,870,214,601,309]) (D 875 (C [66,628,875,723,214,601,309]) (C [66,628,497,996,879,601,309])))),
  (27096321857632, (D 466 (D 610 (D 619 (D 870 (C [124,497,870,214,601,309,619]) (C [124,875,723,214,601,309,619])) (D 870 (C [66,628,497,870,214,601,309]) (C [66,628,875,723,214,601,309]))) (C [66,614,231,170,466,601,309])) (D 619 (D 870 (C [124,497,870,214,601,309,619]) (C [124,875,471,214,601,309,619])) (D 870 (C [66,628,497,870,214,601,309]) (C [66,628,875,471,214,601,309])))))
]

private theorem pass29 : block29.all approved = true := by decide +kernel

private def block30 : List (Nat × Cert) := [
  (29295345113184, (D 619 (C [214,601,309,619,376,875,723]) (D 624 (C [214,601,624,997,376,875,723]) (C [66,628,875,723,214,601,309])))),
  (25784176842848, (D 603 (C [121,998,230,603,185,621,364]) (D 608 (C [121,998,608,442,185,621,364]) (C [121,998,230,729,612,621,364])))),
  (25852896319584, (D 580 (D 742 (D 603 (D 998 (C [482,603,185,621,364,121,998]) (C [109,482,603,185,621,364,1003])) (D 998 (C [608,442,185,621,364,121,998]) (C [109,608,442,185,621,364,1003]))) (C [121,746,580,442,185,621,364])) (D 603 (D 998 (C [482,603,185,621,364,121,998]) (C [109,482,603,185,621,364,1003])) (D 998 (C [608,442,185,621,364,121,998]) (C [109,608,442,185,621,364,1003]))))),
  (28051919575136, (D 621 (D 603 (C [109,482,603,185,621,364,1003]) (C [109,608,442,185,621,364,1003])) (D 603 (C [109,482,603,626,243,364,1003]) (C [109,608,442,626,243,364,1003])))),
  (25921615796320, (D 994 (C [109,608,442,185,621,994,730]) (D 998 (C [608,442,185,621,364,121,998]) (C [109,608,442,185,621,364,1003])))),
  (28120639051872, (D 621 (D 994 (C [109,608,442,185,621,994,730]) (C [109,608,442,185,621,364,1003])) (D 994 (C [109,608,442,626,243,994,730]) (C [109,608,442,626,243,364,1003])))),
  (30319662307424, (D 617 (C [109,608,617,122,243,994,730]) (D 621 (C [109,608,442,185,621,994,730]) (C [109,608,442,626,243,994,730])))),
  (25991442569312, (D 589 (C [121,872,216,589,185,621,364]) (D 594 (C [121,872,594,442,185,621,364]) (C [121,872,216,862,598,621,364])))),
  (25993590052960, (D 589 (D 872 (C [468,589,185,621,364,121,872]) (C [95,468,589,185,621,364,877])) (D 872 (C [594,442,185,621,364,121,872]) (C [95,594,442,185,621,364,877])))),
  (28192613308512, (D 589 (D 621 (C [95,468,589,185,621,364,877]) (C [95,468,589,626,243,364,877])) (D 621 (C [95,594,442,185,621,364,877]) (C [95,594,442,626,243,364,877])))),
  (25995737536608, (D 868 (C [95,594,442,185,621,868,863]) (D 872 (C [594,442,185,621,364,121,872]) (C [95,594,442,185,621,364,877])))),
  (28194760792160, (D 621 (D 868 (C [95,594,442,185,621,868,863]) (C [95,594,442,185,621,364,877])) (D 868 (C [95,594,442,626,243,868,863]) (C [95,594,442,626,243,364,877])))),
  (30393784047712, (D 617 (C [95,594,617,122,243,868,863]) (D 621 (C [95,594,442,185,621,868,863]) (C [95,594,442,626,243,868,863])))),
  (26987876030560, (D 858 (C [124,497,996,858,216,589,871]) (D 862 (C [124,497,996,228,363,862,871]) (C [124,497,996,228,867,589,871])))),
  (27056595507296, (D 366 (D 337 (D 858 (D 996 (C [124,497,996,858,216,337,871]) (C [124,1001,737,858,216,337,871])) (D 996 (C [124,497,996,228,867,337,871]) (C [124,1001,737,228,867,337,871]))) (C [124,497,366,347,216,589,871])) (D 337 (D 858 (D 996 (C [124,497,996,858,216,337,871]) (C [124,1001,737,858,216,337,871])) (D 996 (C [124,497,996,228,867,337,871]) (C [124,1001,737,228,867,337,871]))) (D 858 (D 996 (C [124,497,996,858,216,589,871]) (C [124,1001,737,858,216,589,871])) (D 996 (C [124,497,996,228,867,589,871]) (C [124,1001,737,228,867,589,871])))))),
  (29255618762848, (D 480 (D 858 (D 871 (C [216,589,871,376,1001,737,858]) (C [216,876,619,376,1001,737,858])) (D 871 (C [867,589,871,376,1001,737,228]) (C [867,876,619,376,1001,737,228]))) (D 120 (C [83,120,619,376,1001,485,452]) (D 858 (D 871 (C [124,1001,485,858,216,589,871]) (C [124,1001,485,858,216,876,619])) (D 871 (C [124,1001,485,228,867,589,871]) (C [124,1001,485,228,867,876,619]))))))
]

private theorem pass30 : block30.all approved = true := by decide +kernel

private def block31 : List (Nat × Cert) := [
  (27194034460768, (D 996 (C [858,216,589,871,124,497,996]) (D 1001 (C [107,858,216,589,871,124,1001]) (C [107,858,216,589,871,1006,350])))),
  (29393057716320, (D 871 (D 1001 (C [107,858,216,589,871,376,1001]) (C [107,858,216,589,871,1006,350])) (D 1001 (C [107,858,216,876,619,376,1001]) (C [107,858,216,876,619,1006,350])))),
  (28054101661792, (D 855 (C [109,482,855,878,243,364,1003]) (D 860 (C [109,860,722,878,243,364,1003]) (C [243,364,1003,865,349,722,878])))),
  (28122821138528, (D 495 (D 994 (D 860 (C [109,860,722,878,243,994,604]) (C [243,994,604,865,349,722,878])) (D 860 (C [109,860,722,878,243,364,1003]) (C [243,364,1003,865,349,722,878]))) (D 92 (C [83,92,878,243,364,499,452]) (D 466 (C [97,722,878,243,364,499,466]) (D 994 (D 860 (C [470,878,243,994,604,109,860]) (C [97,470,878,243,994,604,865])) (D 860 (C [470,878,243,364,1003,109,860]) (C [97,470,878,243,364,1003,865]))))))),
  (30321844394080, (D 869 (D 860 (C [109,860,869,122,243,994,604]) (C [122,243,994,604,865,349,869])) (D 860 (C [109,860,722,878,243,994,604]) (C [243,994,604,865,349,722,878])))),
  (28260260092000, (D 994 (C [243,994,604,865,349,722,878]) (D 999 (C [349,722,878,999,483,604,865]) (C [243,364,1003,865,349,722,878])))),
  (30459283347552, (D 869 (D 994 (C [122,243,994,604,865,349,869]) (C [122,999,483,604,865,349,869])) (D 994 (C [243,994,604,865,349,722,878]) (C [999,483,604,865,349,722,878])))),
  (29257766246496, (D 858 (C [468,876,619,376,1001,737,858]) (D 863 (C [95,468,876,619,376,1001,863]) (C [876,619,376,1001,737,228,867])))),
  (29395205199968, (D 720 (D 241 (D 858 (D 1001 (C [468,876,241,376,1001,107,858]) (C [468,876,241,1006,350,107,858])) (D 1001 (C [95,468,876,241,376,1001,863]) (C [95,468,876,241,1006,350,863]))) (C [876,619,376,245,170,452,720])) (D 858 (D 1001 (C [468,876,619,376,1001,107,858]) (C [468,876,619,1006,350,107,858])) (D 1001 (C [95,468,876,619,376,1001,863]) (C [95,468,876,619,1006,350,863]))))),
  (29463924676704, (D 997 (C [95,468,876,997,229,350,863]) (D 1001 (C [95,468,876,619,376,1001,863]) (C [95,468,876,619,1006,350,863])))),
  (30323991877728, (D 856 (C [122,243,994,856,214,349,869]) (D 860 (C [109,860,869,122,243,994,604]) (C [122,243,994,604,865,349,869])))),
  (30461430831200, (D 994 (D 856 (C [122,243,994,856,214,349,869]) (C [122,243,994,604,865,349,869])) (D 856 (C [122,999,483,856,214,349,869]) (C [122,999,483,604,865,349,869])))),
  (30530150307936, (D 994 (C [856,214,349,869,122,243,994]) (D 999 (C [483,856,214,349,869,122,999]) (C [110,483,856,214,349,869,1004])))),
  (27094211074144, (D 718 (C [124,497,870,718,202,736,745]) (D 722 (C [124,497,870,214,349,722,745]) (C [124,497,870,214,727,736,745])))),
  (27096358557792, (D 323 (D 366 (D 718 (D 870 (C [124,497,870,718,202,323,745]) (C [124,875,597,718,202,323,745])) (D 870 (C [124,497,870,214,727,323,745]) (C [124,875,597,214,727,323,745]))) (D 718 (D 870 (C [124,497,870,718,202,323,745]) (C [124,875,597,718,202,323,745])) (D 870 (C [124,497,870,214,727,323,745]) (C [124,875,597,214,727,323,745])))) (D 366 (C [124,497,366,333,202,736,745]) (D 718 (D 870 (C [124,497,870,718,202,736,745]) (C [124,875,597,718,202,736,745])) (D 870 (C [124,497,870,214,727,736,745]) (C [124,875,597,214,727,736,745])))))),
  (29295381813344, (D 466 (D 718 (D 745 (C [202,736,745,376,875,597,718]) (C [202,750,997,376,875,597,718])) (D 745 (C [727,736,745,376,875,597,214]) (C [727,750,997,376,875,597,214]))) (D 120 (C [69,120,997,376,875,471,438]) (D 718 (D 745 (C [124,875,471,718,202,736,745]) (C [124,875,471,718,202,750,997])) (D 745 (C [124,875,471,214,727,736,745]) (C [124,875,471,214,727,750,997]))))))
]

private theorem pass31 : block31.all approved = true := by decide +kernel

private def block32 : List (Nat × Cert) := [
  (27200511514720, (D 996 (C [732,202,722,745,124,497,996]) (D 1001 (C [107,732,202,722,745,124,1001]) (C [107,732,202,722,745,1006,350])))),
  (29399534770272, (D 745 (D 1001 (C [107,732,202,722,745,376,1001]) (C [107,732,202,722,745,1006,350])) (D 1001 (C [107,732,202,750,871,376,1001]) (C [107,732,202,750,871,1006,350])))),
  (28192682514528, (D 715 (C [95,468,715,752,243,364,877]) (D 720 (C [95,720,582,752,243,364,877]) (C [243,364,877,725,335,582,752])))),
  (28194829998176, (D 78 (D 495 (D 994 (D 452 (D 720 (D 868 (C [78,752,243,868,863,95,720]) (C [78,752,243,364,877,95,720])) (D 868 (C [78,752,243,868,863,725,335]) (C [78,752,243,364,877,725,335]))) (D 720 (D 868 (C [78,752,243,868,863,95,720]) (C [78,752,243,364,877,95,720])) (D 868 (C [78,752,243,868,863,725,335]) (C [78,752,243,364,877,725,335])))) (C [69,78,752,999,231,170,438])) (C [69,78,752,243,364,499,438])) (D 452 (D 495 (D 994 (D 720 (D 868 (C [582,752,243,868,863,95,720]) (C [582,752,243,364,877,95,720])) (D 868 (C [83,582,752,243,868,863,725]) (C [83,582,752,243,364,877,725]))) (C [83,582,752,999,231,170,452])) (C [83,582,752,243,364,499,452])) (D 495 (D 720 (D 868 (C [456,752,243,868,863,95,720]) (C [456,752,243,364,877,95,720])) (D 868 (C [83,456,752,243,868,863,725]) (C [83,456,752,243,364,877,725]))) (D 720 (D 868 (C [456,752,243,868,863,95,720]) (C [456,752,243,364,877,95,720])) (D 868 (C [83,456,752,243,868,863,725]) (C [83,456,752,243,364,877,725]))))))),
  (30393853253728, (D 743 (D 720 (C [95,720,743,122,243,868,863]) (C [122,243,868,863,725,335,743])) (D 720 (C [95,720,582,752,243,868,863]) (C [243,868,863,725,335,582,752])))),
  (28265696958560, (D 994 (C [243,994,856,739,335,582,752]) (D 999 (C [335,582,752,999,483,856,739]) (C [243,364,1003,739,335,582,752])))),
  (30464720214112, (D 743 (D 994 (C [122,243,994,856,739,335,743]) (C [122,999,483,856,739,335,743])) (D 994 (C [243,994,856,739,335,582,752]) (C [999,483,856,739,335,582,752])))),
  (29295448922208, (D 718 (C [454,750,997,376,875,597,718]) (D 723 (C [81,454,750,997,376,875,723]) (C [750,997,376,875,597,214,727])))),
  (29399601879136, (D 580 (D 241 (D 732 (D 1001 (C [454,750,241,376,1001,107,732]) (C [454,750,241,1006,350,107,732])) (D 1001 (C [81,454,750,241,376,1001,737]) (C [81,454,750,241,1006,350,737]))) (C [750,871,376,245,170,438,580])) (D 732 (D 1001 (C [454,750,871,376,1001,107,732]) (C [454,750,871,1006,350,107,732])) (D 1001 (C [81,454,750,871,376,1001,737]) (C [81,454,750,871,1006,350,737]))))),
  (29468321355872, (D 997 (C [81,454,750,997,229,350,737]) (D 1001 (C [81,454,750,871,376,1001,737]) (C [81,454,750,871,1006,350,737])))),
  (30393920362592, (D 716 (C [122,243,868,716,200,335,743]) (D 720 (C [95,720,743,122,243,868,863]) (C [122,243,868,863,725,335,743])))),
  (30464787322976, (D 994 (D 730 (C [122,243,994,730,200,335,743]) (C [122,243,994,856,739,335,743])) (D 730 (C [122,999,483,730,200,335,743]) (C [122,999,483,856,739,335,743])))),
  (30533506799712, (D 994 (C [730,200,335,743,122,243,994]) (D 999 (C [483,730,200,335,743,122,999]) (C [110,483,730,200,335,743,1004])))),
  (24893003668576, (D 591 (D 465 (D 92 (C [83,92,465,488,231,156,326]) (C [628,371,996,879,97,722,591])) (C [628,371,996,879,475,722,591])) (D 596 (D 465 (D 92 (C [83,92,465,488,231,156,326]) (C [66,628,371,996,879,97,596])) (C [66,628,371,996,879,475,596])) (C [66,628,371,996,879,601,435])))),
  (24895151152224, (D 240 (D 596 (D 870 (C [66,628,371,870,214,475,596]) (C [66,628,371,240,879,475,596])) (D 870 (C [66,628,371,870,214,601,435]) (C [66,628,371,240,879,601,435]))) (D 577 (D 596 (D 870 (C [66,628,245,870,214,475,596]) (C [66,628,245,996,879,475,596])) (D 870 (C [66,628,245,870,214,601,435]) (C [66,628,245,996,879,601,435]))) (C [66,628,245,156,326,587,435])))),
  (27094174407776, (D 596 (D 619 (C [124,371,870,214,475,596,619]) (C [66,628,371,870,214,475,596])) (D 619 (C [124,371,870,214,601,435,619]) (C [66,628,371,870,214,601,435]))))
]

private theorem pass32 : block32.all approved = true := by decide +kernel

private def block33 : List (Nat × Cert) := [
  (24897298635872, (D 870 (C [66,628,371,870,214,601,435]) (D 875 (C [66,628,875,723,214,601,435]) (C [66,628,371,996,879,601,435])))),
  (27096321891424, (D 340 (D 610 (D 619 (D 870 (C [124,371,870,214,601,435,619]) (C [124,875,723,214,601,435,619])) (D 870 (C [66,628,371,870,214,601,435]) (C [66,628,875,723,214,601,435]))) (C [66,614,231,156,340,601,435])) (D 619 (D 870 (C [124,371,870,214,601,435,619]) (C [124,875,345,214,601,435,619])) (D 870 (C [66,628,371,870,214,601,435]) (C [66,628,875,345,214,601,435]))))),
  (29295345146976, (D 619 (D 120 (D 493 (C [83,120,493,488,231,156,326]) (C [619,502,875,723,214,601,435])) (C [124,875,723,214,601,435,619])) (D 624 (D 120 (D 493 (C [83,120,493,488,231,156,326]) (C [997,502,875,723,214,601,624])) (C [124,875,723,214,601,624,997])) (C [66,628,875,723,214,601,435])))),
  (25991442603104, (D 589 (C [121,872,216,589,185,621,490]) (D 594 (C [121,872,594,316,185,621,490]) (C [121,872,216,463,598,621,490])))),
  (25993590086752, (D 589 (D 872 (C [342,589,185,621,490,121,872]) (C [95,342,589,185,621,490,877])) (D 872 (C [594,316,185,621,490,121,872]) (C [95,594,316,185,621,490,877])))),
  (28192613342304, (D 589 (D 621 (C [95,342,589,185,621,490,877]) (C [95,342,589,626,243,490,877])) (D 621 (C [95,594,316,185,621,490,877]) (C [95,594,316,626,243,490,877])))),
  (25995737570400, (D 868 (C [95,594,316,185,621,868,464]) (D 872 (C [594,316,185,621,490,121,872]) (C [95,594,316,185,621,490,877])))),
  (28194760825952, (D 621 (D 868 (C [95,594,316,185,621,868,464]) (C [95,594,316,185,621,490,877])) (D 868 (C [95,594,316,626,243,868,464]) (C [95,594,316,626,243,490,877])))),
  (30393784081504, (D 617 (C [95,594,617,122,243,868,464]) (D 621 (C [95,594,316,185,621,868,464]) (C [95,594,316,626,243,868,464])))),
  (27094211107936, (D 718 (C [124,371,870,718,202,449,745]) (D 722 (C [124,371,870,214,475,722,745]) (C [124,371,870,214,727,449,745])))),
  (27096358591584, (D 718 (D 870 (C [124,371,870,718,202,449,745]) (C [124,875,597,718,202,449,745])) (D 870 (C [124,371,870,214,727,449,745]) (C [124,875,597,214,727,449,745])))),
  (29295381847136, (D 718 (D 340 (D 745 (D 120 (D 493 (C [69,120,493,488,231,156,312]) (C [745,502,875,597,718,202,449])) (C [124,875,597,718,202,449,745])) (D 120 (D 493 (C [69,120,493,488,231,156,312]) (C [997,502,875,597,718,202,750])) (C [124,875,597,718,202,750,997]))) (D 745 (D 120 (D 493 (C [69,120,493,488,231,156,312]) (C [69,120,745,502,875,345,312])) (C [124,875,345,718,202,449,745])) (D 120 (D 493 (C [69,120,493,488,231,156,312]) (C [69,120,997,502,875,345,312])) (C [124,875,345,718,202,750,997])))) (D 340 (D 745 (D 120 (D 493 (C [69,120,493,488,231,156,312]) (C [745,502,875,597,214,727,449])) (C [124,875,597,214,727,449,745])) (D 493 (C [156,340,727,750,493,488,231]) (C [727,750,997,502,875,597,214]))) (D 745 (D 120 (D 493 (C [69,120,493,488,231,156,312]) (C [745,502,875,345,214,727,449])) (C [124,875,345,214,727,449,745])) (D 120 (D 493 (C [69,120,493,488,231,156,312]) (C [997,502,875,345,214,727,750])) (C [124,875,345,214,727,750,997])))))),
  (27200511548512, (D 996 (C [732,202,449,745,124,371,996]) (D 1001 (C [107,732,202,449,745,124,1001]) (C [107,732,202,449,745,1006,476])))),
  (29399534804064, (D 745 (D 1001 (D 120 (D 493 (C [69,120,493,474,217,156,312]) (C [745,502,1001,107,732,202,449])) (C [107,732,202,449,745,124,1001])) (C [107,732,202,449,745,1006,476])) (D 1001 (D 120 (D 493 (C [69,120,493,474,217,156,312]) (C [871,502,1001,107,732,202,750])) (C [107,732,202,750,871,124,1001])) (C [107,732,202,750,871,1006,476])))),
  (28192682548320, (D 715 (C [95,342,715,752,243,490,877]) (D 720 (C [95,720,582,752,243,490,877]) (D 78 (D 451 (C [69,78,451,488,231,156,312]) (C [78,752,243,490,877,725,461])) (C [83,582,752,243,490,877,725]))))),
  (28194830031968, (D 868 (D 720 (C [95,720,582,752,243,868,464]) (D 78 (D 451 (C [69,78,451,488,231,156,312]) (C [78,752,243,868,464,725,461])) (C [83,582,752,243,868,464,725]))) (D 720 (C [95,720,582,752,243,490,877]) (D 78 (D 451 (C [69,78,451,488,231,156,312]) (C [78,752,243,490,877,725,461])) (C [83,582,752,243,490,877,725])))))
]

private theorem pass33 : block33.all approved = true := by decide +kernel

private def block34 : List (Nat × Cert) := [
  (30393853287520, (D 743 (D 720 (C [95,720,743,122,243,868,464]) (D 451 (D 78 (C [69,78,451,488,231,156,312]) (C [83,743,122,243,868,464,725])) (C [122,243,868,464,725,461,743]))) (D 720 (C [95,720,582,752,243,868,464]) (D 451 (D 78 (C [69,78,451,488,231,156,312]) (C [83,582,752,243,868,464,725])) (C [243,868,464,725,461,582,752]))))),
  (28265696992352, (D 226 (D 868 (D 78 (D 369 (D 451 (C [69,78,451,474,217,156,312]) (D 994 (C [78,752,243,994,226,739,461]) (D 999 (C [78,752,999,357,226,739,461]) (C [78,752,243,490,1003,739,461])))) (C [69,78,752,243,490,373,312])) (D 994 (C [83,582,752,243,994,226,739]) (D 999 (C [83,582,752,999,357,226,739]) (C [83,582,752,243,490,1003,739])))) (D 78 (C [69,78,752,873,217,156,312]) (C [83,582,752,873,217,226,739]))) (D 868 (D 78 (D 369 (D 451 (C [69,78,451,474,217,156,312]) (D 994 (C [78,752,243,994,856,739,461]) (D 999 (C [69,78,752,999,231,156,312]) (C [78,752,243,490,1003,739,461])))) (C [69,78,752,243,490,373,312])) (D 994 (C [83,582,752,243,994,856,739]) (D 999 (C [83,582,752,999,231,856,739]) (C [83,582,752,243,490,1003,739])))) (D 78 (C [69,78,752,873,217,156,312]) (D 994 (C [83,582,752,243,994,856,739]) (D 999 (C [83,582,752,999,231,856,739]) (C [83,582,752,243,490,1003,739]))))))),
  (30464720247904, (D 994 (D 226 (D 743 (D 451 (D 78 (C [69,78,451,474,217,156,312]) (C [83,582,451,474,217,226,739])) (C [122,243,994,226,739,461,743])) (D 451 (D 78 (C [69,78,451,474,217,156,312]) (C [83,582,451,474,217,226,739])) (C [243,994,226,739,461,582,752]))) (D 743 (D 451 (D 78 (C [69,78,451,474,217,156,312]) (C [83,743,122,243,994,856,739])) (C [122,243,994,856,739,461,743])) (D 451 (D 78 (C [69,78,451,474,217,156,312]) (C [83,582,752,243,994,856,739])) (C [243,994,856,739,461,582,752])))) (D 226 (D 743 (D 451 (D 78 (C [69,78,451,474,217,156,312]) (C [83,582,451,474,217,226,739])) (C [122,999,357,226,739,461,743])) (D 451 (D 78 (C [69,78,451,474,217,156,312]) (C [83,582,451,474,217,226,739])) (C [999,357,226,739,461,582,752]))) (D 743 (D 451 (D 78 (C [69,78,451,474,217,156,312]) (C [83,743,122,999,231,856,739])) (C [122,999,231,856,739,461,743])) (D 78 (C [69,78,752,999,231,156,312]) (C [83,582,752,999,231,856,739])))))),
  (29295448956000, (D 340 (D 580 (D 493 (C [750,493,488,231,156,312,580]) (D 718 (C [328,750,997,502,875,597,718]) (D 723 (C [81,328,750,997,502,875,723]) (C [750,997,502,875,597,214,727])))) (D 120 (D 493 (C [69,120,493,488,231,156,312]) (D 718 (C [997,502,875,597,718,328,750]) (D 723 (C [997,502,875,723,81,328,750]) (C [997,502,875,597,214,727,750])))) (D 718 (C [328,750,997,124,875,597,718]) (D 723 (C [81,328,750,997,124,875,723]) (C [750,997,124,875,597,214,727]))))) (D 580 (D 493 (C [750,493,488,231,156,312,580]) (C [750,997,502,875,345,312,580])) (D 120 (D 493 (C [69,120,493,488,231,156,312]) (C [69,120,997,502,875,345,312])) (D 718 (C [328,750,997,124,875,345,718]) (D 723 (C [81,328,750,997,124,875,723]) (C [750,997,124,875,345,214,727]))))))),
  (29399601912928, (D 580 (D 493 (C [750,493,474,217,156,312,580]) (D 241 (D 732 (D 1001 (C [328,750,241,502,1001,107,732]) (C [328,750,241,1006,476,107,732])) (D 1001 (C [81,328,750,241,502,1001,737]) (C [81,328,750,241,1006,476,737]))) (C [750,871,502,245,156,312,580]))) (D 732 (D 1001 (D 120 (D 493 (C [69,120,493,474,217,156,312]) (C [871,502,1001,107,732,328,750])) (C [328,750,871,124,1001,107,732])) (C [328,750,871,1006,476,107,732])) (D 1001 (D 120 (D 493 (C [69,120,493,474,217,156,312]) (C [871,502,1001,737,81,328,750])) (C [81,328,750,871,124,1001,737])) (C [81,328,750,871,1006,476,737]))))),
  (29468321389664, (D 997 (C [81,328,750,997,229,476,737]) (D 1001 (D 120 (D 493 (C [69,120,493,474,217,156,312]) (C [871,502,1001,737,81,328,750])) (C [81,328,750,871,124,1001,737])) (C [81,328,750,871,1006,476,737])))),
  (30393920396384, (D 716 (C [122,243,868,716,200,461,743]) (D 720 (C [95,720,743,122,243,868,464]) (C [122,243,868,464,725,461,743])))),
  (30464787356768, (D 994 (D 730 (C [122,243,994,730,200,461,743]) (C [122,243,994,856,739,461,743])) (D 730 (C [122,999,357,730,200,461,743]) (C [122,999,357,856,739,461,743])))),
  (30533506833504, (D 994 (C [730,200,461,743,122,243,994]) (D 999 (C [357,730,200,461,743,122,999]) (C [110,357,730,200,461,743,1004])))),
  (24892901954688, (D 717 (C [754,371,996,879,223,596,717]) (D 722 (C [80,754,371,996,879,223,722]) (C [80,754,371,996,879,727,449])))),
  (24895049438336, (D 870 (D 722 (C [80,754,371,870,865,223,722]) (C [80,754,371,870,865,727,449])) (D 722 (C [80,754,371,996,879,223,722]) (C [80,754,371,996,879,727,449])))),
  (27094072693888, (D 340 (D 367 (D 722 (D 745 (C [124,623,870,340,223,722,745]) (C [80,754,623,870,340,223,722])) (D 745 (C [124,623,870,340,727,449,745]) (C [80,754,623,870,340,727,449]))) (D 722 (D 745 (C [124,371,870,340,223,722,745]) (C [80,754,371,870,340,223,722])) (D 745 (C [124,371,870,340,727,449,745]) (C [80,754,371,870,340,727,449])))) (D 367 (C [124,623,870,865,223,344,367]) (D 722 (D 745 (C [124,371,870,865,223,722,745]) (C [80,754,371,870,865,223,722])) (D 745 (C [124,371,870,865,727,449,745]) (C [80,754,371,870,865,727,449])))))),
  (24897196921984, (D 870 (C [80,754,371,870,340,727,449]) (D 875 (C [80,754,875,597,340,727,449]) (C [80,754,371,996,879,727,449])))),
  (27096220177536, (D 197 (D 861 (C [178,488,861,597,340,727,197]) (D 745 (D 870 (C [124,623,870,340,727,197,745]) (C [124,875,597,340,727,197,745])) (D 870 (C [80,754,623,870,340,727,197]) (C [80,754,875,597,340,727,197])))) (D 745 (D 870 (C [124,623,870,340,727,449,745]) (C [124,875,597,340,727,449,745])) (D 870 (C [754,623,870,340,727,449,80]) (C [754,875,597,340,727,449,80]))))),
  (29295243433088, (D 745 (C [250,875,597,340,727,449,745]) (D 750 (C [250,875,597,340,727,750,997]) (C [80,754,875,597,340,727,449])))),
  (25991373395072, (D 715 (C [121,872,342,715,738,747,238]) (D 720 (C [121,872,720,582,738,747,238]) (C [121,872,342,463,724,747,238]))))
]

private theorem pass34 : block34.all approved = true := by decide +kernel

private def block35 : List (Nat × Cert) := [
  (25993520878720, (D 872 (D 715 (C [342,715,738,747,238,121,872]) (C [720,582,738,747,238,121,872])) (D 715 (C [95,342,715,738,747,238,877]) (C [95,720,582,738,747,238,877])))),
  (28192544134272, (D 211 (D 238 (D 994 (C [178,488,994,877,95,342,211]) (D 715 (D 747 (C [95,342,715,738,747,238,877]) (C [95,342,715,752,369,238,877])) (D 747 (C [95,720,582,738,747,238,877]) (C [95,720,582,752,369,238,877])))) (C [248,369,490,877,95,342,211])) (D 715 (D 747 (C [95,342,715,738,747,490,877]) (C [95,342,715,752,369,490,877])) (D 747 (C [95,720,582,738,747,490,877]) (C [95,720,582,752,369,490,877]))))),
  (25995668362368, (D 868 (C [95,720,582,738,747,868,464]) (D 872 (C [720,582,738,747,238,121,872]) (C [95,720,582,738,747,238,877])))),
  (28194691617920, (D 868 (D 747 (C [95,720,582,738,747,868,464]) (C [95,720,582,752,369,868,464])) (D 747 (C [95,720,582,738,747,490,877]) (C [95,720,582,752,369,490,877])))),
  (30393714873472, (D 743 (C [95,720,743,122,369,868,464]) (D 747 (C [95,720,582,738,747,868,464]) (C [95,720,582,752,369,868,464])))),
  (27094206911616, (D 718 (C [124,623,870,718,328,449,745]) (D 722 (C [124,623,870,865,223,722,745]) (C [124,623,870,865,727,449,745])))),
  (27096354395264, (D 718 (D 870 (C [124,623,870,718,328,449,745]) (C [124,875,597,718,328,449,745])) (D 870 (C [124,623,870,340,727,449,745]) (C [124,875,597,340,727,449,745])))),
  (29295377650816, (D 493 (D 718 (D 745 (C [250,875,597,718,328,449,745]) (C [250,875,597,718,328,750,493])) (D 745 (C [250,875,597,340,727,449,745]) (C [250,875,597,340,727,750,493]))) (D 93 (D 718 (D 745 (C [875,93,718,328,449,745,250]) (C [875,93,718,328,750,997,250])) (D 745 (C [875,93,340,727,449,745,250]) (C [875,93,340,727,750,997,250]))) (C [22,178,502,875,597,340,97])))),
  (27200507352192, (D 996 (C [732,328,449,745,124,623,996]) (D 1001 (C [107,732,328,449,745,124,1001]) (C [107,732,328,449,745,1006,224])))),
  (29399530607744, (D 607 (D 580 (D 745 (D 1001 (C [107,732,328,449,745,250,1001]) (C [107,732,328,449,745,1006,224])) (D 1001 (C [107,732,328,750,871,250,1001]) (C [107,732,328,750,871,1006,224]))) (C [107,732,328,449,584,607,224])) (D 580 (D 745 (D 1001 (C [107,732,328,449,745,250,1001]) (C [107,732,328,449,745,1006,224])) (D 1001 (C [107,732,328,750,871,250,1001]) (C [107,732,328,750,871,1006,224]))) (D 745 (D 1001 (C [107,732,328,449,745,250,1001]) (C [107,732,328,449,745,1006,224])) (D 1001 (C [107,732,328,750,871,250,1001]) (C [107,732,328,750,871,1006,224])))))),
  (28192678352000, (D 715 (C [95,342,715,752,369,490,877]) (D 720 (C [95,720,582,752,369,490,877]) (C [209,582,752,369,490,877,725])))),
  (28194825835648, (D 720 (D 868 (C [95,720,582,752,369,868,464]) (C [95,720,582,752,369,490,877])) (D 868 (C [209,582,752,369,868,464,725]) (C [209,582,752,369,490,877,725])))),
  (30393849091200, (D 720 (D 743 (C [95,720,743,122,369,868,464]) (C [95,720,582,752,369,868,464])) (D 743 (C [122,369,868,464,725,209,743]) (C [369,868,464,725,209,582,752])))),
  (28265692796032, (D 994 (C [209,582,752,369,994,856,739]) (D 999 (C [209,582,752,999,357,856,739]) (C [209,582,752,369,490,1003,739])))),
  (30464716051584, (D 478 (D 994 (D 743 (C [122,369,994,478,739,209,743]) (C [369,994,478,739,209,582,752])) (D 743 (C [122,999,357,478,739,209,743]) (C [999,357,478,739,209,582,752]))) (D 78 (D 451 (C [488,357,856,739,209,78,451]) (D 994 (D 743 (C [856,739,209,743,122,369,994]) (C [856,739,209,78,752,369,994])) (D 743 (C [357,856,739,209,743,122,999]) (C [357,856,739,209,78,752,999])))) (C [22,178,488,357,856,739,83])))),
  (29295444759680, (D 718 (C [328,750,997,250,875,597,718]) (D 723 (C [81,328,750,997,250,875,723]) (C [750,997,250,875,597,340,727]))))
]

private theorem pass35 : block35.all approved = true := by decide +kernel

private def block36 : List (Nat × Cert) := [
  (29399597716608, (D 732 (D 1001 (C [328,750,871,250,1001,107,732]) (C [328,750,871,1006,224,107,732])) (D 1001 (C [81,328,750,871,250,1001,737]) (C [81,328,750,871,1006,224,737])))),
  (29468317193344, (D 997 (C [81,328,750,997,355,476,737]) (D 1001 (C [81,328,750,871,250,1001,737]) (C [81,328,750,871,1006,476,737])))),
  (30393916200064, (D 716 (C [122,369,868,716,739,209,743]) (D 720 (C [95,720,743,122,369,868,464]) (C [122,369,868,464,725,209,743])))),
  (30464783160448, (D 730 (D 994 (C [122,369,994,730,725,209,743]) (C [122,999,357,730,725,209,743])) (D 994 (C [122,369,994,856,739,209,743]) (C [122,999,357,856,739,209,743])))),
  (30533502637184, (D 994 (C [730,725,209,743,122,369,994]) (D 999 (C [609,730,725,209,743,122,999]) (C [110,609,730,725,209,743,1004])))),
  (24893003666560, (D 591 (C [628,371,996,879,223,722,591]) (D 596 (C [66,628,371,996,879,223,596]) (C [66,628,371,996,879,601,435])))),
  (24895151150208, (D 183 (D 596 (D 870 (C [66,628,371,870,865,223,596]) (C [66,628,371,996,879,223,596])) (D 870 (C [66,628,371,870,865,601,183]) (C [66,628,371,996,879,601,183]))) (D 749 (D 596 (D 870 (C [628,371,870,865,223,596,66]) (C [628,371,996,879,223,596,66])) (D 870 (C [628,371,870,865,601,435,66]) (C [628,371,996,879,601,435,66]))) (C [22,192,628,371,996,753,83])))),
  (27094174405760, (D 340 (D 367 (D 596 (D 619 (C [124,749,870,340,223,596,619]) (C [66,628,749,870,340,223,596])) (D 619 (C [124,749,870,340,601,435,619]) (C [66,628,749,870,340,601,435]))) (D 596 (D 619 (C [124,371,870,340,223,596,619]) (C [66,628,371,870,340,223,596])) (D 619 (C [124,371,870,340,601,435,619]) (C [66,628,371,870,340,601,435])))) (D 367 (C [124,749,870,865,223,344,367]) (D 596 (D 619 (C [124,371,870,865,223,596,619]) (C [66,628,371,870,865,223,596])) (D 619 (C [124,371,870,865,601,435,619]) (C [66,628,371,870,865,601,435])))))),
  (24897298633856, (D 870 (C [66,628,371,870,340,601,435]) (D 875 (C [66,628,875,723,340,601,435]) (C [66,628,371,996,879,601,435])))),
  (27096321889408, (D 183 (D 861 (C [178,488,861,723,340,601,183]) (D 619 (D 870 (C [124,749,870,340,601,183,619]) (C [124,875,723,340,601,183,619])) (D 870 (C [66,628,749,870,340,601,183]) (C [66,628,875,723,340,601,183])))) (D 619 (D 870 (C [124,749,870,340,601,435,619]) (C [124,875,723,340,601,435,619])) (D 870 (C [628,749,870,340,601,435,66]) (C [628,875,723,340,601,435,66]))))),
  (29295345144960, (D 619 (C [250,875,723,340,601,435,619]) (D 624 (C [250,875,723,340,601,624,997]) (C [66,628,875,723,340,601,435])))),
  (25991442601088, (D 589 (C [121,872,342,589,612,621,238]) (D 594 (C [121,872,594,575,612,621,238]) (C [121,872,342,463,598,621,238])))),
  (25993590084736, (D 872 (D 589 (C [342,589,612,621,238,121,872]) (C [594,575,612,621,238,121,872])) (D 589 (C [95,342,589,612,621,238,877]) (C [95,594,575,612,621,238,877])))),
  (28192613340288, (D 211 (D 238 (D 994 (C [178,488,994,877,95,342,211]) (D 589 (D 621 (C [95,342,589,612,621,238,877]) (C [95,342,589,626,369,238,877])) (D 621 (C [95,594,575,612,621,238,877]) (C [95,594,575,626,369,238,877])))) (C [248,369,490,877,95,342,211])) (D 238 (D 589 (D 621 (C [95,342,589,612,621,238,877]) (C [95,342,589,626,369,238,877])) (D 621 (C [95,594,575,612,621,238,877]) (C [95,594,575,626,369,238,877]))) (D 720 (D 589 (D 621 (C [490,877,95,342,589,612,621]) (C [369,490,877,95,342,589,626])) (D 621 (C [490,877,95,594,575,612,621]) (C [369,490,877,95,594,575,626]))) (C [22,248,369,490,877,725,83]))))),
  (25995737568384, (D 868 (C [95,594,575,612,621,868,464]) (D 872 (C [594,575,612,621,238,121,872]) (C [95,594,575,612,621,238,877])))),
  (28194760823936, (D 868 (D 621 (C [95,594,575,612,621,868,464]) (C [95,594,575,626,369,868,464])) (D 621 (C [95,594,575,612,621,490,877]) (C [95,594,575,626,369,490,877]))))
]

private theorem pass36 : block36.all approved = true := by decide +kernel

private def block37 : List (Nat × Cert) := [
  (30393784079488, (D 617 (C [95,594,617,122,369,868,464]) (D 621 (C [95,594,575,612,621,868,464]) (C [95,594,575,626,369,868,464])))),
  (27094211105920, (D 718 (C [124,623,870,718,328,449,745]) (D 722 (C [124,623,870,865,223,722,745]) (C [124,623,870,865,727,449,745])))),
  (27096358589568, (D 718 (D 870 (C [124,623,870,718,328,449,745]) (C [124,875,597,718,328,449,745])) (D 870 (C [124,623,870,340,727,449,745]) (C [124,875,597,340,727,449,745])))),
  (29295381845120, (D 493 (D 718 (D 745 (C [250,875,597,718,328,449,745]) (C [250,875,597,718,328,750,493])) (D 745 (C [250,875,597,340,727,449,745]) (C [250,875,597,340,727,750,493]))) (D 93 (D 718 (D 745 (C [875,93,718,328,449,745,250]) (C [875,93,718,328,750,997,250])) (D 745 (C [875,93,340,727,449,745,250]) (C [875,93,340,727,750,997,250]))) (C [22,178,502,875,597,340,97])))),
  (27200511546496, (D 996 (C [732,328,449,745,124,623,996]) (D 1001 (C [107,732,328,449,745,124,1001]) (C [107,732,328,449,745,1006,224])))),
  (29399534802048, (D 1001 (D 745 (C [107,732,328,449,745,250,1001]) (C [107,732,328,750,871,250,1001])) (D 745 (C [107,732,328,449,745,1006,224]) (C [107,732,328,750,871,1006,224])))),
  (28192682546304, (D 715 (C [95,342,715,752,369,490,877]) (D 720 (C [95,720,582,752,369,490,877]) (C [209,582,752,369,490,877,725])))),
  (28194830029952, (D 720 (D 868 (C [95,720,582,752,369,868,464]) (C [95,720,582,752,369,490,877])) (D 868 (C [209,582,752,369,868,464,725]) (C [209,582,752,369,490,877,725])))),
  (30393853285504, (D 720 (D 743 (C [95,720,743,122,369,868,464]) (C [95,720,582,752,369,868,464])) (D 743 (C [122,369,868,464,725,209,743]) (C [369,868,464,725,209,582,752])))),
  (28265696990336, (D 994 (C [209,582,752,369,994,856,739]) (D 999 (C [209,582,752,999,357,856,739]) (C [209,582,752,369,490,1003,739])))),
  (30464720245888, (D 78 (D 743 (D 994 (C [122,369,994,856,739,209,743]) (C [122,999,357,856,739,209,743])) (D 994 (C [78,752,369,994,856,739,209]) (C [78,752,999,357,856,739,209]))) (D 478 (D 743 (D 994 (C [83,743,122,369,994,478,739]) (C [83,743,122,999,357,478,739])) (D 994 (C [83,582,752,369,994,478,739]) (C [83,582,752,999,357,478,739]))) (C [22,178,488,357,856,739,83])))),
  (29295448953984, (D 718 (C [328,750,997,250,875,597,718]) (D 723 (C [81,328,750,997,250,875,723]) (C [750,997,250,875,597,340,727])))),
  (29399601910912, (D 732 (D 1001 (C [328,750,871,250,1001,107,732]) (C [328,750,871,1006,224,107,732])) (D 1001 (C [81,328,750,871,250,1001,737]) (C [81,328,750,871,1006,224,737])))),
  (29468321387648, (D 997 (C [81,328,750,997,355,476,737]) (D 1001 (C [81,328,750,871,250,1001,737]) (C [81,328,750,871,1006,476,737])))),
  (30393920394368, (D 716 (C [122,369,868,716,739,209,743]) (D 720 (C [95,720,743,122,369,868,464]) (C [122,369,868,464,725,209,743])))),
  (30464787354752, (D 730 (D 994 (C [122,369,994,730,725,209,743]) (C [122,999,357,730,725,209,743])) (D 994 (C [122,369,994,856,739,209,743]) (C [122,999,357,856,739,209,743]))))
]

private theorem pass37 : block37.all approved = true := by decide +kernel

private def block38 : List (Nat × Cert) := [
  (30533506831488, (D 994 (C [730,725,209,743,122,369,994]) (D 999 (C [609,730,725,209,743,122,999]) (C [110,609,730,725,209,743,1004])))),
  (24893003668608, (D 591 (C [628,371,996,879,223,722,591]) (D 596 (C [66,628,371,996,879,223,596]) (C [66,628,371,996,879,601,435])))),
  (24895151152256, (D 183 (D 596 (D 870 (C [66,628,371,870,865,223,596]) (C [66,628,371,996,879,223,596])) (D 870 (C [66,628,371,870,865,601,183]) (C [66,628,371,996,879,601,183]))) (D 749 (D 596 (D 870 (C [628,371,870,865,223,596,66]) (C [628,371,996,879,223,596,66])) (D 870 (C [628,371,870,865,601,435,66]) (C [628,371,996,879,601,435,66]))) (C [22,192,628,371,996,753,83])))),
  (27094174407808, (D 619 (D 596 (C [124,371,870,865,223,596,619]) (C [124,371,870,865,601,435,619])) (D 596 (C [66,628,371,870,865,223,596]) (C [66,628,371,870,865,601,435])))),
  (24897298635904, (D 870 (D 861 (D 340 (C [340,601,435,66,628,371,870]) (C [22,178,488,861,345,326,83])) (C [66,628,371,870,865,601,435])) (D 875 (D 861 (D 340 (C [723,340,601,435,66,628,875]) (C [22,178,488,861,345,326,83])) (C [66,628,875,723,865,601,435])) (C [66,628,371,996,879,601,435])))),
  (27096321891456, (D 619 (D 183 (D 870 (D 861 (D 340 (C [178,488,861,723,340,601,183]) (C [22,178,488,861,345,326,83])) (C [124,371,870,865,601,183,619])) (D 861 (D 340 (C [178,488,861,723,340,601,183]) (C [22,178,488,861,345,326,83])) (C [124,875,723,865,601,183,619]))) (D 870 (D 861 (D 340 (C [340,601,435,619,124,371,870]) (C [22,178,488,861,345,326,83])) (C [124,371,870,865,601,435,619])) (D 861 (D 340 (C [723,340,601,435,619,124,875]) (C [22,178,488,861,345,326,83])) (C [124,875,723,865,601,435,619])))) (D 183 (D 870 (D 861 (D 340 (C [340,601,183,66,628,371,870]) (C [22,178,488,861,345,326,83])) (C [66,628,371,870,865,601,183])) (D 861 (D 340 (C [723,340,601,183,66,628,875]) (C [22,178,488,861,345,326,83])) (C [66,628,875,723,865,601,183]))) (D 870 (D 861 (D 340 (C [340,601,435,66,628,371,870]) (C [22,178,488,861,345,326,83])) (C [628,371,870,865,601,435,66])) (D 340 (C [628,875,723,340,601,435,66]) (C [22,192,628,875,345,326,83])))))),
  (29295345147008, (D 183 (D 493 (D 120 (D 340 (D 619 (C [250,875,723,340,601,183,619]) (D 624 (C [493,250,875,723,340,601,624]) (C [66,628,875,723,340,601,183]))) (C [83,120,493,250,875,345,326])) (D 340 (D 619 (C [124,875,723,340,601,183,619]) (D 624 (C [124,875,723,340,601,624,493]) (C [66,628,875,723,340,601,183]))) (D 861 (C [22,178,488,861,345,326,83]) (D 619 (C [124,875,345,865,601,183,619]) (D 624 (C [124,875,345,865,601,624,493]) (C [66,628,875,345,865,601,183])))))) (D 340 (C [178,502,875,723,340,601,183]) (C [22,178,502,875,345,326,83]))) (D 493 (D 120 (D 340 (D 619 (C [250,875,723,340,601,435,619]) (D 624 (C [493,250,875,723,340,601,624]) (C [628,875,723,340,601,435,66]))) (C [83,120,493,250,875,345,326])) (D 340 (D 619 (C [124,875,723,340,601,435,619]) (D 624 (C [124,875,723,340,601,624,493]) (C [628,875,723,340,601,435,66]))) (D 861 (C [22,178,488,861,345,326,83]) (D 619 (C [124,875,345,865,601,435,619]) (D 624 (C [124,875,345,865,601,624,493]) (C [22,192,628,875,345,326,83])))))) (D 340 (D 619 (C [875,723,340,601,435,619,250]) (D 624 (C [875,723,340,601,624,997,250]) (C [875,723,340,601,435,66,628]))) (C [22,178,502,875,345,326,83]))))),
  (25991442603136, (D 589 (C [121,872,342,589,612,621,238]) (D 594 (C [121,872,594,316,612,621,238]) (C [121,872,342,463,598,621,238])))),
  (25993590086784, (D 872 (D 589 (C [342,589,612,621,238,121,872]) (C [594,316,612,621,238,121,872])) (D 589 (C [95,342,589,612,621,238,877]) (C [95,594,316,612,621,238,877])))),
  (28192613342336, (D 589 (D 621 (C [95,342,589,612,621,490,877]) (D 369 (C [95,342,589,626,369,490,877]) (D 994 (C [22,178,488,994,373,326,83]) (C [95,342,589,626,999,490,877])))) (D 621 (C [95,594,316,612,621,490,877]) (D 369 (C [95,594,316,626,369,490,877]) (D 994 (C [22,178,488,994,373,326,83]) (C [95,594,316,626,999,490,877])))))),
  (25995737570432, (D 868 (C [95,594,316,612,621,868,464]) (D 872 (C [594,316,612,621,238,121,872]) (C [95,594,316,612,621,238,877])))),
  (28194760825984, (D 868 (D 621 (C [95,594,316,612,621,868,464]) (D 369 (C [95,594,316,626,369,868,464]) (D 994 (C [22,178,488,994,373,326,83]) (C [95,594,316,626,999,868,464])))) (D 621 (C [95,594,316,612,621,490,877]) (D 369 (C [95,594,316,626,369,490,877]) (D 994 (C [22,178,488,994,373,326,83]) (C [95,594,316,626,999,490,877])))))),
  (30393784081536, (D 617 (C [95,594,617,122,369,868,464]) (D 621 (C [95,594,316,612,621,868,464]) (C [95,594,316,626,369,868,464])))),
  (27094211107968, (D 718 (C [124,371,870,718,328,449,745]) (D 722 (C [124,371,870,865,223,722,745]) (C [124,371,870,865,727,449,745])))),
  (27096358591616, (D 870 (D 718 (C [124,371,870,718,328,449,745]) (D 861 (D 340 (C [340,727,449,745,124,371,870]) (C [22,178,488,861,345,312,69])) (C [124,371,870,865,727,449,745]))) (D 718 (C [124,875,597,718,328,449,745]) (D 861 (D 340 (C [597,340,727,449,745,124,875]) (C [22,178,488,861,345,312,69])) (C [124,875,597,865,727,449,745]))))),
  (29295381847168, (D 493 (D 745 (D 718 (C [250,875,597,718,328,449,745]) (D 340 (C [250,875,597,340,727,449,745]) (D 861 (C [22,178,488,861,345,312,69]) (C [250,875,345,865,727,449,745])))) (D 718 (C [250,875,597,718,328,750,493]) (D 340 (C [250,875,597,340,727,750,493]) (D 861 (C [22,178,488,861,345,312,69]) (C [250,875,345,865,727,750,493]))))) (D 340 (D 93 (D 745 (D 718 (C [875,93,718,328,449,745,250]) (C [875,93,340,727,449,745,250])) (D 718 (C [875,93,718,328,750,997,250]) (C [875,93,340,727,750,997,250]))) (C [22,178,502,875,597,340,97])) (C [22,178,502,875,345,312,69]))))
]

private theorem pass38 : block38.all approved = true := by decide +kernel

private def block39 : List (Nat × Cert) := [
  (27200511548544, (D 996 (C [732,328,449,745,124,371,996]) (D 1001 (C [107,732,328,449,745,124,1001]) (C [107,732,328,449,745,1006,224])))),
  (29399534804096, (D 1001 (D 745 (C [107,732,328,449,745,250,1001]) (C [107,732,328,750,871,250,1001])) (D 745 (C [107,732,328,449,745,1006,224]) (C [107,732,328,750,871,1006,224])))),
  (28192682548352, (D 78 (D 594 (D 211 (D 994 (C [178,488,994,877,95,342,211]) (D 715 (C [752,999,490,877,95,342,715]) (D 720 (C [78,752,999,490,877,95,720]) (C [78,752,999,490,877,725,209])))) (D 369 (D 715 (C [752,369,490,877,95,342,715]) (D 720 (C [78,752,369,490,877,95,720]) (C [78,752,369,490,877,725,209]))) (D 994 (C [22,178,488,994,373,312,69]) (C [69,78,752,999,490,373,312])))) (D 994 (C [22,178,488,994,877,599,69]) (C [69,78,752,999,490,877,599]))) (D 594 (D 211 (D 994 (C [178,488,994,877,95,342,211]) (D 715 (C [752,999,490,877,95,342,715]) (D 720 (C [582,752,999,490,877,95,720]) (C [83,582,752,999,490,877,725])))) (D 369 (D 715 (C [752,369,490,877,95,342,715]) (D 720 (C [582,752,369,490,877,95,720]) (C [83,582,752,369,490,877,725]))) (D 994 (C [22,178,488,994,373,312,69]) (D 715 (C [752,999,490,373,312,594,715]) (D 720 (C [582,752,999,490,877,95,720]) (C [83,582,752,999,490,877,725])))))) (D 994 (C [22,178,488,994,877,599,69]) (D 715 (C [752,999,490,877,95,342,715]) (D 720 (C [582,752,999,490,877,95,720]) (C [83,582,752,999,490,877,725]))))))),
  (28194830032000, (D 720 (D 78 (D 868 (D 369 (C [78,752,369,868,464,95,720]) (D 994 (C [22,178,488,994,373,312,69]) (C [69,78,752,999,490,373,312]))) (D 369 (C [78,752,369,490,877,95,720]) (D 994 (C [22,178,488,994,373,312,69]) (C [69,78,752,999,490,373,312])))) (D 868 (D 369 (C [582,752,369,868,464,95,720]) (D 994 (C [22,178,488,994,373,312,69]) (C [582,752,999,868,464,95,720]))) (D 369 (C [582,752,369,490,877,95,720]) (D 994 (C [22,178,488,994,373,312,69]) (C [582,752,999,490,877,95,720]))))) (D 78 (D 868 (D 369 (C [78,752,369,868,464,725,209]) (D 994 (C [22,178,488,994,373,312,69]) (C [69,78,752,999,490,373,312]))) (D 369 (C [78,752,369,490,877,725,209]) (D 994 (C [22,178,488,994,373,312,69]) (C [69,78,752,999,490,373,312])))) (D 868 (D 369 (C [83,582,752,369,868,464,725]) (D 994 (C [22,178,488,994,373,312,69]) (C [83,582,752,999,868,464,725]))) (D 994 (C [22,178,488,994,877,725,83]) (C [83,582,752,999,490,877,725])))))),
  (30393853287552, (D 720 (D 743 (C [95,720,743,122,369,868,464]) (C [95,720,582,752,369,868,464])) (D 743 (C [122,369,868,464,725,209,743]) (C [369,868,464,725,209,582,752])))),
  (28265696992384, (D 994 (D 369 (C [209,582,752,369,994,856,739]) (D 868 (C [22,178,474,868,373,312,69]) (C [209,582,752,873,994,856,739]))) (D 999 (C [209,582,752,999,357,856,739]) (D 369 (C [209,582,752,369,490,1003,739]) (D 868 (C [22,178,474,868,373,312,69]) (C [209,582,752,873,490,1003,739])))))),
  (30464720247936, (D 78 (D 743 (D 994 (C [122,369,994,856,739,209,743]) (C [122,999,357,856,739,209,743])) (D 994 (C [78,752,369,994,856,739,209]) (C [78,752,999,357,856,739,209]))) (D 478 (D 743 (D 994 (C [83,743,122,369,994,478,739]) (C [83,743,122,999,357,478,739])) (D 994 (C [83,582,752,369,994,478,739]) (C [83,582,752,999,357,478,739]))) (C [22,178,488,357,856,739,83])))),
  (29295448956032, (D 718 (C [328,750,997,250,875,597,718]) (D 723 (C [81,328,750,997,250,875,723]) (D 340 (C [750,997,250,875,597,340,727]) (D 861 (C [22,178,488,861,345,312,69]) (C [750,997,250,875,345,865,727])))))),
  (29399601912960, (D 732 (D 1001 (C [328,750,871,250,1001,107,732]) (C [328,750,871,1006,224,107,732])) (D 1001 (C [81,328,750,871,250,1001,737]) (C [81,328,750,871,1006,224,737])))),
  (29468321389696, (D 997 (D 355 (C [81,328,750,997,355,476,737]) (D 854 (C [22,178,474,854,359,312,69]) (C [81,328,750,997,859,476,737]))) (D 1001 (C [81,328,750,871,250,1001,737]) (C [81,328,750,871,1006,476,737])))),
  (30393920396416, (D 716 (C [122,369,868,716,739,209,743]) (D 720 (C [95,720,743,122,369,868,464]) (C [122,369,868,464,725,209,743])))),
  (30464787356800, (D 730 (D 994 (C [122,369,994,730,725,209,743]) (C [122,999,357,730,725,209,743])) (D 994 (C [122,369,994,856,739,209,743]) (C [122,999,357,856,739,209,743])))),
  (30533506833536, (D 994 (C [730,725,209,743,122,369,994]) (D 999 (C [357,730,725,209,743,122,999]) (C [110,357,730,725,209,743,1004])))),
  (23514217387073, (C [29,311,621,238,177,487,104])),
  (23618370344001, (C [29,311,621,238,177,473,90])),
  (24717881971777, (D 731 (C [114,1005,237,610,731,754,371]) (D 736 (C [114,1005,237,736,206,754,371]) (C [114,1005,741,449,206,754,371]))))
]

private theorem pass39 : block39.all approved = true := by decide +kernel

private def block40 : List (Nat × Cert) := [
  (23687089820737, (C [29,311,621,238,177,473,90])),
  (24786601448513, (D 996 (D 736 (C [102,489,736,206,754,371,996]) (C [102,741,449,206,754,371,996])) (D 736 (C [489,736,206,754,371,114,1005]) (C [741,449,206,754,371,114,1005])))),
  (26985624704065, (D 736 (D 745 (C [102,489,736,745,250,623,996]) (C [102,489,736,206,754,623,996])) (D 745 (C [102,741,449,745,250,623,996]) (C [102,741,449,206,754,623,996])))),
  (23755809297473, (C [29,311,621,238,177,473,90])),
  (24855320925249, (D 996 (C [102,741,449,206,754,371,996]) (D 1001 (C [102,741,449,206,754,1001,611]) (C [741,449,206,754,371,114,1005])))),
  (27054344180801, (D 745 (D 996 (C [102,741,449,745,250,623,996]) (C [102,741,449,745,250,1001,611])) (D 996 (C [102,741,449,206,754,623,996]) (C [102,741,449,206,754,1001,611])))),
  (29253367436353, (D 745 (C [102,741,449,745,250,1001,611]) (D 750 (C [102,741,750,115,250,1001,611]) (C [102,741,449,206,754,1001,611])))),
  (24924040401985, (C [29,311,607,224,177,473,90])),
  (27123063657537, (C [29,311,607,224,177,473,90])),
  (29322086913089, (C [29,311,607,224,177,473,90])),
  (24927261627457, (D 717 (C [114,879,223,596,717,754,371]) (D 722 (C [114,879,223,722,206,754,371]) (C [114,879,727,449,206,754,371])))),
  (24929409111105, (D 722 (D 870 (C [88,475,722,206,754,371,870]) (C [475,722,206,754,371,114,879])) (D 870 (C [88,727,449,206,754,371,870]) (C [727,449,206,754,371,114,879])))),
  (27128432366657, (D 722 (D 745 (C [88,475,722,745,250,623,870]) (C [88,475,722,206,754,623,870])) (D 745 (C [88,727,449,745,250,623,870]) (C [88,727,449,206,754,623,870])))),
  (24931556594753, (D 870 (C [88,727,449,206,754,371,870]) (D 875 (C [88,727,449,206,754,875,597]) (C [727,449,206,754,371,114,879])))),
  (27130579850305, (D 870 (D 745 (C [88,727,449,745,250,623,870]) (C [88,727,449,206,754,623,870])) (D 745 (C [88,727,449,745,250,875,597]) (C [88,727,449,206,754,875,597])))),
  (29329603105857, (D 745 (C [88,727,449,745,250,875,597]) (D 750 (C [88,727,750,115,250,875,597]) (C [88,727,449,206,754,875,597]))))
]

private theorem pass40 : block40.all approved = true := by decide +kernel

private def block41 : List (Nat × Cert) := [
  (23584044160065, (C [29,311,621,238,177,473,90])),
  (25783067415617, (D 99 (D 325 (D 238 (C [29,325,747,238,177,473,90]) (D 729 (C [747,490,247,998,356,729,73]) (D 734 (C [747,490,247,998,734,582,73]) (C [747,490,247,998,356,99,738])))) (D 238 (D 621 (C [29,311,621,238,177,473,90]) (D 729 (C [73,747,238,625,998,356,729]) (D 734 (C [73,747,238,625,998,734,330]) (C [747,238,177,473,90,99,738])))) (D 729 (C [73,747,490,247,998,356,729]) (D 734 (C [73,747,490,247,998,734,330]) (C [747,490,247,998,356,99,738]))))) (D 325 (D 238 (C [29,325,747,238,177,473,90]) (C [29,325,747,490,247,998,104])) (D 238 (D 621 (C [29,311,621,238,177,473,90]) (D 729 (C [73,747,238,625,998,104,729]) (D 734 (C [73,747,238,625,998,734,330]) (C [747,238,625,998,104,855,738])))) (D 729 (C [73,747,490,247,998,104,729]) (D 734 (C [73,747,490,247,998,734,330]) (C [747,490,247,998,104,855,738]))))))),
  (23652763636801, (C [29,311,621,238,177,473,90])),
  (25851786892353, (D 325 (D 238 (C [29,325,747,238,177,473,90]) (D 868 (D 729 (D 998 (C [747,490,247,998,356,729,73]) (C [747,490,1003,235,356,729,73])) (D 998 (C [747,490,247,998,734,582,73]) (C [747,490,1003,235,734,582,73]))) (C [29,325,747,490,247,872,90]))) (D 729 (D 998 (D 238 (D 621 (C [29,311,621,238,177,473,90]) (C [73,747,238,625,998,356,729])) (C [73,747,490,247,998,356,729])) (C [73,747,490,1003,235,356,729])) (D 998 (D 238 (D 621 (C [29,311,621,238,177,473,90]) (C [73,747,238,625,998,734,330])) (C [73,747,490,247,998,734,330])) (C [73,747,490,1003,235,734,330]))))),
  (28050810147905, (D 747 (D 729 (C [73,747,490,1003,235,356,729]) (C [73,747,490,1003,235,734,582])) (D 729 (C [117,490,1003,235,356,729,752]) (C [117,490,1003,235,734,582,752])))),
  (23721483113537, (C [29,311,621,238,177,473,90])),
  (25920506369089, (D 994 (C [73,747,994,856,235,734,582]) (D 998 (D 238 (D 621 (C [29,311,621,238,177,473,90]) (C [73,747,238,625,998,734,582])) (C [73,747,490,247,998,734,582])) (C [73,747,490,1003,235,734,582])))),
  (28119529624641, (D 747 (D 994 (C [73,747,994,856,235,734,582]) (C [73,747,490,1003,235,734,582])) (D 994 (C [117,994,856,235,734,582,752]) (C [117,490,1003,235,734,582,752])))),
  (30318552880193, (D 743 (D 238 (D 621 (C [29,311,621,238,177,473,90]) (C [235,734,743,626,369,994,856])) (C [235,734,743,248,369,994,856])) (D 747 (C [73,747,994,856,235,734,582]) (C [235,734,582,752,369,994,856])))),
  (26023585584193, (C [29,311,607,224,177,473,90])),
  (28222608839745, (C [29,311,607,224,177,473,90])),
  (30421632095297, (C [29,311,607,224,177,473,90])),
  (26025733067841, (D 715 (C [73,747,490,1003,872,342,715]) (D 720 (C [73,747,490,1003,872,720,582]) (D 85 (C [747,490,1003,872,342,85,724]) (D 463 (C [747,490,1003,872,90,463,724]) (C [29,311,607,224,177,473,90])))))),
  (26027880551489, (D 715 (D 872 (C [73,747,490,1003,872,342,715]) (C [73,747,490,877,221,342,715])) (D 872 (C [73,747,490,1003,872,720,582]) (C [73,747,490,877,221,720,582])))),
  (28226903807041, (D 715 (D 747 (C [73,747,490,877,221,342,715]) (C [117,490,877,221,342,715,752])) (D 747 (C [73,747,490,877,221,720,582]) (C [117,490,877,221,720,582,752])))),
  (26030028035137, (D 868 (D 86 (C [73,747,868,86,221,720,582]) (D 464 (C [73,747,868,464,221,720,582]) (C [29,311,607,224,177,473,90]))) (D 872 (C [73,747,490,1003,872,720,582]) (C [73,747,490,877,221,720,582]))))
]

private theorem pass41 : block41.all approved = true := by decide +kernel

private def block42 : List (Nat × Cert) := [
  (28229051290689, (D 325 (D 747 (D 868 (D 86 (C [747,868,86,221,720,582,73]) (D 464 (C [29,325,747,868,464,221,90]) (C [29,311,607,224,177,473,90]))) (C [747,490,877,221,720,582,73])) (D 868 (D 86 (C [86,221,720,582,752,117,868]) (D 464 (C [117,868,464,221,720,582,752]) (C [29,311,607,224,177,473,90]))) (C [117,490,877,221,720,582,752]))) (D 464 (D 854 (C [311,607,854,464,221,720,330]) (D 747 (D 868 (C [73,747,868,464,221,720,330]) (C [73,747,490,877,221,720,330])) (D 868 (C [117,868,464,221,720,330,752]) (C [117,490,877,221,720,330,752])))) (C [311,607,224,177,473,720,330])))),
  (30428074546241, (D 325 (D 621 (D 86 (D 743 (C [868,86,221,720,743,1004,369]) (D 747 (C [868,86,221,720,582,73,747]) (C [868,86,221,720,582,752,369]))) (D 464 (C [29,311,621,868,464,221,90]) (C [29,311,607,224,177,473,90]))) (D 86 (D 743 (C [86,221,720,743,626,369,868]) (D 747 (C [747,868,86,221,720,582,73]) (C [86,221,720,582,752,369,868]))) (D 464 (D 743 (C [221,720,743,626,369,868,464]) (D 747 (C [29,325,747,868,464,221,90]) (C [221,720,582,752,369,868,464]))) (C [29,311,607,224,177,473,90])))) (D 464 (D 743 (C [221,720,743,1004,369,868,464]) (D 747 (C [73,747,868,464,221,720,330]) (C [221,720,330,752,369,868,464]))) (C [311,607,224,177,473,720,330])))),
  (23620584936513, (C [29,311,621,238,177,459,76])),
  (23689304413249, (C [29,311,621,238,177,459,76])),
  (26987839296577, (D 858 (C [250,623,996,858,342,715,871]) (D 862 (C [102,489,862,871,250,623,996]) (C [102,867,715,871,250,623,996])))),
  (23758023889985, (C [29,311,621,238,177,459,76])),
  (27056558773313, (D 85 (D 492 (C [76,85,871,250,623,492,459]) (D 858 (D 996 (C [85,871,250,623,996,858,342]) (C [85,871,250,1001,611,858,342])) (D 996 (C [85,871,250,623,996,102,867]) (C [85,871,250,1001,611,102,867])))) (D 858 (D 996 (C [90,715,871,250,623,996,858]) (C [90,715,871,250,1001,611,858])) (D 996 (C [715,871,250,623,996,102,867]) (C [715,871,250,1001,611,102,867]))))),
  (29255582028865, (D 871 (D 858 (C [250,1001,611,858,342,715,871]) (C [102,867,715,871,250,1001,611])) (D 858 (C [115,250,1001,611,858,342,876]) (C [102,867,876,115,250,1001,611])))),
  (26025766622273, (C [29,311,607,224,177,459,76])),
  (27125278250049, (C [29,311,607,224,177,459,76])),
  (29324301505601, (C [29,311,607,224,177,459,76])),
  (27193997726785, (D 996 (C [250,623,996,858,342,715,871]) (D 1001 (D 607 (D 224 (C [29,311,607,224,177,459,76]) (C [233,858,342,715,871,250,1001])) (C [250,1001,611,858,342,715,871])) (D 607 (D 224 (C [29,311,607,224,177,459,76]) (C [476,233,858,342,715,871,1006])) (C [342,715,871,1006,476,611,858]))))),
  (29393020982337, (D 871 (D 85 (D 1001 (D 607 (D 224 (C [29,311,607,224,177,459,76]) (C [233,858,342,85,871,250,1001])) (C [85,871,250,1001,611,858,342])) (D 224 (C [76,85,871,1006,224,177,459]) (C [85,871,1006,476,233,858,342]))) (D 1001 (D 607 (D 224 (C [29,311,607,224,177,459,76]) (C [29,311,607,476,233,858,90])) (C [90,715,871,250,1001,611,858])) (D 607 (D 224 (C [29,311,607,224,177,459,76]) (C [29,311,607,476,233,858,90])) (C [90,715,871,1006,476,611,858])))) (D 85 (D 1001 (D 607 (D 224 (C [29,311,607,224,177,459,76]) (C [233,858,342,876,115,250,1001])) (C [115,250,1001,611,858,342,876])) (D 607 (D 224 (C [29,311,607,224,177,459,76]) (C [476,233,858,342,876,115,1006])) (C [115,1006,476,611,858,342,876]))) (D 1001 (D 607 (D 224 (C [29,311,607,224,177,459,76]) (C [29,311,607,476,233,858,90])) (C [90,876,115,250,1001,611,858])) (D 607 (D 224 (C [29,311,607,224,177,459,76]) (C [29,311,607,476,233,858,90])) (C [90,876,115,1006,476,611,858])))))),
  (23656018416705, (C [29,311,621,238,177,459,76])),
  (28054064927809, (D 855 (C [117,490,1003,235,356,855,878]) (D 860 (C [117,490,1003,235,860,596,878]) (C [117,490,1003,865,223,596,878])))),
  (23724737893441, (C [29,311,621,238,177,459,76]))
]

private theorem pass42 : block42.all approved = true := by decide +kernel

private def block43 : List (Nat × Cert) := [
  (28122784404545, (D 994 (D 860 (C [117,994,730,235,860,596,878]) (C [117,994,730,865,223,596,878])) (D 860 (C [117,490,1003,235,860,596,878]) (C [117,490,1003,865,223,596,878])))),
  (30321807660097, (D 478 (D 621 (C [29,311,621,994,478,459,76]) (D 113 (C [76,113,626,369,994,478,459]) (D 860 (D 869 (C [117,994,478,235,860,869,626]) (C [117,994,478,235,860,596,878])) (D 869 (C [117,994,478,865,223,869,626]) (C [117,994,478,865,223,596,878]))))) (D 860 (D 869 (D 238 (D 621 (C [29,311,621,238,177,459,76]) (C [177,487,860,869,626,369,238])) (C [860,869,248,369,994,730,235])) (C [860,596,878,369,994,730,235])) (D 869 (D 238 (D 621 (C [29,311,621,238,177,459,76]) (C [223,869,626,369,994,730,865])) (C [223,869,248,369,994,730,865])) (C [223,596,878,369,994,730,865]))))),
  (24927328736321, (C [29,311,607,224,177,459,76])),
  (28225863619649, (C [29,311,607,224,177,459,76])),
  (30424886875201, (C [29,311,607,224,177,459,76])),
  (28260223358017, (D 994 (C [100,865,223,596,878,117,994]) (D 999 (C [100,865,223,596,878,999,357]) (C [865,223,596,878,117,490,1003])))),
  (30459246613569, (D 994 (D 869 (D 238 (D 621 (C [29,311,621,238,177,459,76]) (C [100,865,223,869,626,369,994])) (C [100,865,223,869,248,369,994])) (C [100,865,223,596,878,369,994])) (D 869 (D 238 (D 621 (C [29,311,621,238,177,459,76]) (C [100,865,223,869,626,999,357])) (C [100,865,223,869,248,999,357])) (C [100,865,223,596,878,999,357])))),
  (23691451896897, (C [29,311,621,238,177,459,76])),
  (23760171373633, (C [29,311,621,238,177,459,76])),
  (29257729512513, (D 858 (C [115,250,1001,611,858,342,876]) (D 863 (C [115,250,1001,863,221,342,876]) (C [102,867,876,115,250,1001,611])))),
  (26027914105921, (C [29,311,607,224,177,459,76])),
  (28226937361473, (C [29,311,607,224,177,459,76])),
  (29326448989249, (C [29,311,607,224,177,459,76])),
  (29395168465985, (D 1001 (D 858 (D 607 (D 224 (C [29,311,607,224,177,459,76]) (C [233,858,342,876,115,250,1001])) (C [115,250,1001,611,858,342,876])) (C [115,250,1001,863,221,342,876])) (D 858 (D 607 (D 224 (C [29,311,607,224,177,459,76]) (C [476,233,858,342,876,115,1006])) (C [115,1006,476,611,858,342,876])) (C [115,1006,476,863,221,342,876])))),
  (29463887942721, (D 997 (C [103,476,863,221,342,876,997]) (D 1001 (C [863,221,342,876,115,250,1001]) (C [476,863,221,342,876,115,1006])))),
  (23726885377089, (C [29,311,621,238,177,459,76]))
]

private theorem pass43 : block43.all approved = true := by decide +kernel

private def block44 : List (Nat × Cert) := [
  (30323955143745, (D 478 (D 621 (C [29,311,621,994,478,459,76]) (D 856 (C [88,475,869,626,369,994,856]) (D 860 (C [869,626,369,994,478,235,860]) (C [475,869,626,369,994,478,865])))) (D 718 (D 100 (D 238 (D 621 (C [29,311,621,238,177,459,76]) (D 856 (C [88,475,869,626,369,994,856]) (D 860 (C [869,626,369,238,177,487,860]) (C [475,869,626,369,994,100,865])))) (D 856 (C [88,475,869,248,369,994,856]) (D 860 (C [869,248,369,994,100,235,860]) (C [475,869,248,369,994,100,865])))) (D 621 (C [29,311,621,994,730,235,104]) (D 856 (C [88,475,869,626,369,994,856]) (D 860 (C [869,626,369,994,730,235,860]) (C [475,869,626,369,994,730,865]))))) (D 100 (D 238 (D 621 (C [29,311,621,238,177,459,76]) (C [869,626,369,238,177,459,727])) (D 856 (C [88,475,869,248,369,994,856]) (D 860 (C [869,248,369,994,100,235,860]) (C [475,869,248,369,994,100,865])))) (D 621 (C [29,311,621,994,730,235,104]) (D 856 (C [88,475,869,626,369,994,856]) (D 860 (C [869,626,369,994,730,235,860]) (C [475,869,626,369,994,730,865])))))))),
  (24929476219969, (C [29,311,607,224,177,459,76])),
  (27128499475521, (C [29,311,607,224,177,459,76])),
  (30427034358849, (C [29,311,607,224,177,459,76])),
  (30461394097217, (D 856 (D 718 (D 994 (D 621 (C [29,311,621,994,856,718,76]) (C [88,475,869,626,369,994,856])) (D 238 (D 621 (C [29,311,621,238,177,459,76]) (C [88,475,869,626,999,357,856])) (C [88,475,869,248,999,357,856]))) (D 994 (D 238 (D 621 (C [29,311,621,238,177,459,76]) (C [869,626,369,238,177,459,727])) (C [88,475,869,248,369,994,856])) (D 238 (D 621 (C [29,311,621,238,177,459,76]) (C [869,626,369,238,177,459,727])) (C [88,475,869,248,999,357,856])))) (D 718 (D 994 (D 238 (D 621 (C [29,311,621,238,177,459,76]) (C [475,869,626,369,994,100,865])) (C [475,869,248,369,994,100,865])) (D 238 (D 621 (C [29,311,621,238,177,459,76]) (C [475,869,626,999,357,100,865])) (C [475,869,248,999,357,100,865]))) (D 994 (D 238 (D 621 (C [29,311,621,238,177,459,76]) (C [869,626,369,238,177,459,727])) (C [475,869,248,369,994,100,865])) (D 238 (D 621 (C [29,311,621,238,177,459,76]) (C [869,626,369,238,177,459,727])) (C [475,869,248,999,357,100,865])))))),
  (30530113573953, (D 994 (D 238 (D 621 (C [29,311,621,238,177,459,76]) (C [88,475,869,626,369,994,856])) (C [88,475,869,248,369,994,856])) (D 999 (D 238 (D 621 (C [29,311,621,238,177,459,76]) (C [88,475,869,626,999,609,856])) (C [88,475,869,248,999,609,856])) (C [88,475,869,1004,236,609,856])))),
  (23762318857281, (C [29,311,621,238,177,459,76])),
  (26030061589569, (C [29,311,607,224,177,459,76])),
  (28229084845121, (C [29,311,607,224,177,459,76])),
  (30428108100673, (C [29,311,607,224,177,459,76])),
  (24931623703617, (C [29,311,607,224,177,459,76])),
  (27130646959169, (C [29,311,607,224,177,459,76])),
  (29329670214721, (C [29,311,607,224,177,459,76])),
  (26067642553409, (C [29,311,593,210,177,459,76])),
  (28266665808961, (C [29,311,593,210,177,459,76])),
  (30465689064513, (C [29,311,593,210,177,459,76]))
]

private theorem pass44 : block44.all approved = true := by decide +kernel

private def block45 : List (Nat × Cert) := [
  (27201513919553, (C [29,311,593,210,177,459,76])),
  (29400537175105, (C [29,311,593,210,177,459,76])),
  (28335385285697, (C [29,311,593,210,177,459,76])),
  (30534408541249, (C [29,311,593,210,177,459,76])),
  (29469256651841, (C [29,311,593,210,177,459,76])),
  (30603128017985, (C [29,311,593,210,177,459,76])),
  (27128566584385, (D 718 (D 449 (C [250,623,870,718,328,449,745]) (D 71 (C [328,71,745,250,623,870,718]) (C [29,311,607,224,177,459,76]))) (D 722 (C [88,475,722,745,250,623,870]) (D 449 (C [88,727,449,745,250,623,870]) (D 71 (C [71,745,250,623,870,88,727]) (C [29,311,607,224,177,459,76])))))),
  (27130714068033, (D 870 (D 718 (D 449 (C [250,623,870,718,328,449,745]) (D 71 (C [328,71,745,250,623,870,718]) (C [29,311,607,224,177,459,76]))) (D 449 (C [88,727,449,745,250,623,870]) (D 71 (C [71,745,250,623,870,88,727]) (C [29,311,607,224,177,459,76])))) (D 718 (D 449 (C [250,875,597,718,328,449,745]) (D 71 (C [328,71,745,250,875,597,718]) (C [29,311,607,224,177,459,76]))) (D 449 (C [88,727,449,745,250,875,597]) (D 71 (C [71,745,250,875,597,88,727]) (C [29,311,607,224,177,459,76])))))),
  (29329737323585, (D 718 (D 745 (D 449 (C [250,875,597,718,328,449,745]) (D 71 (C [328,71,745,250,875,597,718]) (C [29,311,607,224,177,459,76]))) (C [115,250,875,597,718,328,750])) (D 745 (D 449 (C [88,727,449,745,250,875,597]) (D 71 (C [71,745,250,875,597,88,727]) (C [29,311,607,224,177,459,76]))) (C [88,727,750,115,250,875,597])))),
  (27201581028417, (D 224 (D 875 (D 71 (D 996 (C [996,732,328,71,745,250,623]) (D 1001 (C [71,745,250,1001,863,732,328]) (C [71,745,1006,224,863,732,328]))) (D 449 (D 996 (C [29,311,593,875,996,732,76]) (D 1001 (C [76,449,745,250,1001,863,732]) (C [76,449,745,1006,224,863,732]))) (C [29,311,593,210,177,459,76]))) (D 71 (D 996 (C [71,745,250,623,996,732,328]) (D 1001 (C [71,745,250,1001,863,732,328]) (C [71,745,1006,224,863,732,328]))) (D 449 (D 996 (C [76,449,745,250,623,996,732]) (D 1001 (C [76,449,745,250,1001,863,732]) (C [76,449,745,1006,224,863,732]))) (C [29,311,593,210,177,459,76])))) (D 71 (D 996 (C [732,328,71,745,250,623,996]) (D 1001 (C [233,732,328,71,745,250,1001]) (C [233,732,328,71,745,1006,476]))) (C [29,311,593,210,233,732,76])))),
  (29400604283969, (D 224 (D 1001 (D 745 (D 71 (C [71,745,250,1001,863,732,328]) (D 449 (C [76,449,745,250,1001,863,732]) (C [29,311,593,210,177,459,76]))) (C [115,250,1001,863,732,328,750])) (D 745 (D 71 (C [71,745,1006,224,863,732,328]) (D 449 (C [76,449,745,1006,224,863,732]) (C [29,311,593,210,177,459,76]))) (C [115,1006,224,863,732,328,750]))) (D 71 (D 580 (D 1001 (D 745 (C [233,732,328,71,745,250,1001]) (C [233,732,328,750,115,250,1001])) (D 745 (C [233,732,328,71,745,1006,476]) (C [233,732,328,750,115,1006,476]))) (C [593,210,233,732,328,71,584])) (C [29,311,593,210,233,732,76])))),
  (28227038024769, (D 715 (C [117,490,877,221,342,715,752]) (D 720 (C [117,490,877,221,720,582,752]) (C [117,490,877,725,209,582,752])))),
  (28229185508417, (D 720 (D 868 (D 86 (C [86,221,720,582,752,117,868]) (D 464 (C [117,868,464,221,720,582,752]) (C [29,311,607,224,177,473,90]))) (C [117,490,877,221,720,582,752])) (D 868 (D 86 (C [86,725,209,582,752,117,868]) (D 464 (C [117,868,464,725,209,582,752]) (C [29,311,607,224,177,473,90]))) (C [117,490,877,725,209,582,752])))),
  (30428208763969, (D 743 (D 621 (D 720 (D 86 (C [868,86,221,720,743,1004,369]) (D 464 (C [29,311,621,868,464,221,90]) (C [29,311,607,224,177,473,90]))) (D 86 (C [868,86,725,209,743,1004,369]) (D 464 (C [29,311,621,868,464,221,90]) (C [29,311,607,224,177,473,90])))) (D 720 (D 464 (C [743,626,369,868,464,221,720]) (C [607,224,177,473,720,743,626])) (D 86 (C [86,725,209,743,626,369,868]) (D 464 (C [209,743,626,369,868,464,725]) (C [29,311,607,224,177,473,90]))))) (D 621 (D 720 (D 86 (C [868,86,221,720,582,752,369]) (D 464 (C [29,311,621,868,464,221,90]) (C [29,311,607,224,177,473,90]))) (D 86 (C [868,86,725,209,582,752,369]) (D 464 (C [29,311,621,868,464,221,90]) (C [29,311,607,224,177,473,90])))) (D 720 (D 86 (C [86,221,720,582,752,369,868]) (D 464 (C [582,752,369,868,464,221,720]) (C [29,311,607,224,177,473,90]))) (D 86 (C [86,725,209,582,752,369,868]) (D 464 (C [209,582,752,369,868,464,725]) (C [29,311,607,224,177,473,90]))))))),
  (28266766472257, (D 994 (C [100,739,209,582,752,117,994]) (D 999 (C [100,739,209,582,752,999,357]) (C [739,209,582,752,117,490,1003])))),
  (30465789727809, (D 743 (D 994 (C [100,739,209,743,878,369,994]) (C [100,739,209,743,878,999,357])) (D 994 (C [100,739,209,582,752,369,994]) (C [100,739,209,582,752,999,357]))))
]

private theorem pass45 : block45.all approved = true := by decide +kernel

private def block46 : List (Nat × Cert) := [
  (29329804432449, (D 718 (C [115,250,875,597,718,328,750]) (D 723 (C [115,250,875,723,207,328,750]) (C [88,727,750,115,250,875,597])))),
  (29400671392833, (D 732 (D 1001 (C [115,250,1001,863,732,328,750]) (C [115,1006,476,863,732,328,750])) (D 1001 (C [115,250,1001,737,207,328,750]) (C [115,1006,476,737,207,328,750])))),
  (29469390869569, (D 997 (C [103,476,737,207,328,750,997]) (D 1001 (C [737,207,328,750,115,250,1001]) (C [476,737,207,328,750,115,1006])))),
  (30428275872833, (D 716 (C [74,461,743,1004,369,868,716]) (D 720 (D 86 (C [743,1004,369,868,86,221,720]) (D 464 (C [743,1004,369,868,464,221,720]) (C [29,311,607,224,177,473,90]))) (D 86 (C [461,743,1004,369,868,86,725]) (D 464 (C [461,743,1004,369,868,464,725]) (C [29,311,607,224,177,473,90])))))),
  (30465856836673, (D 621 (D 730 (D 994 (C [994,730,74,461,743,878,369]) (C [74,461,743,878,999,357,730])) (D 994 (C [994,100,739,461,743,878,369]) (C [461,743,878,999,357,100,739]))) (D 205 (C [593,210,205,74,461,743,626]) (D 730 (D 994 (C [74,209,743,626,369,994,730]) (C [74,209,743,626,999,357,730])) (D 994 (C [209,743,626,369,994,100,739]) (C [209,743,626,999,357,100,739])))))),
  (30534576313409, (D 994 (C [74,461,743,878,369,994,730]) (D 999 (C [74,461,743,878,999,609,730]) (C [74,461,743,1004,236,609,730])))),
  (24719023871041, (D 605 (C [114,1005,237,862,605,628,371]) (D 610 (C [114,1005,237,610,192,628,371]) (C [114,1005,615,435,192,628,371])))),
  (24787743347777, (D 591 (D 610 (D 996 (C [102,489,610,192,628,371,996]) (C [489,610,192,628,371,114,1005])) (D 996 (C [102,615,435,192,628,371,996]) (C [615,435,192,628,371,114,1005]))) (D 875 (D 610 (D 996 (C [102,489,610,192,628,371,996]) (C [489,610,192,628,371,114,1005])) (D 996 (C [102,615,435,192,628,371,996]) (C [615,435,192,628,371,114,1005]))) (C [114,879,601,435,192,628,371])))),
  (26986766603329, (D 610 (D 619 (C [102,489,610,619,250,875,996]) (C [102,489,610,192,628,875,996])) (D 619 (C [102,615,435,619,250,875,996]) (C [102,615,435,192,628,875,996])))),
  (24856462824513, (D 996 (C [102,615,435,192,628,371,996]) (D 1001 (C [102,615,435,192,628,1001,863]) (C [615,435,192,628,371,114,1005])))),
  (27055486080065, (D 619 (D 996 (C [102,615,435,619,250,875,996]) (C [102,615,435,619,250,1001,863])) (D 996 (C [102,615,435,192,628,875,996]) (C [102,615,435,192,628,1001,863])))),
  (29254509335617, (D 619 (C [102,615,435,619,250,1001,863]) (D 624 (C [102,615,624,115,250,1001,863]) (C [102,615,435,192,628,1001,863])))),
  (24927329784897, (D 591 (C [114,879,223,855,591,628,371]) (D 596 (C [114,879,223,596,192,628,371]) (C [114,879,601,435,192,628,371])))),
  (24929477268545, (D 596 (D 870 (C [88,475,596,192,628,371,870]) (C [475,596,192,628,371,114,879])) (D 870 (C [88,601,435,192,628,371,870]) (C [601,435,192,628,371,114,879])))),
  (27128500524097, (D 596 (D 619 (D 367 (D 1001 (C [250,1001,870,88,475,596,619]) (C [29,367,1006,224,177,459,76])) (C [88,475,596,619,250,371,870])) (D 367 (D 1001 (C [1001,870,88,475,596,192,628]) (C [29,367,1006,224,177,459,76])) (C [88,475,596,192,628,371,870]))) (D 619 (D 367 (D 1001 (C [250,1001,870,88,601,435,619]) (C [29,367,1006,224,177,459,76])) (C [88,601,435,619,250,371,870])) (D 367 (D 1001 (C [1001,870,88,601,435,192,628]) (C [29,367,1006,224,177,459,76])) (C [88,601,435,192,628,371,870]))))),
  (24931624752193, (D 870 (C [88,601,435,192,628,371,870]) (D 875 (C [88,601,435,192,628,875,856]) (C [601,435,192,628,371,114,879]))))
]

private theorem pass46 : block46.all approved = true := by decide +kernel

private def block47 : List (Nat × Cert) := [
  (27130648007745, (D 619 (D 870 (D 367 (D 1001 (C [250,1001,870,88,601,435,619]) (C [29,367,1006,224,177,459,76])) (C [88,601,435,619,250,371,870])) (C [88,601,435,619,250,875,856])) (D 870 (D 367 (D 1001 (C [1001,870,88,601,435,192,628]) (C [29,367,1006,224,177,459,76])) (C [88,601,435,192,628,371,870])) (C [88,601,435,192,628,875,856])))),
  (29329671263297, (D 619 (C [88,601,435,619,250,875,856]) (D 624 (C [88,601,624,115,250,875,856]) (C [88,601,435,192,628,875,856])))),
  (25784176809025, (D 603 (C [59,621,490,877,998,356,603]) (D 608 (C [59,621,490,877,998,608,589]) (C [621,490,877,998,356,729,612])))),
  (25852896285761, (D 238 (D 311 (C [29,311,621,238,177,459,76]) (D 580 (C [59,621,238,177,459,580,316]) (D 603 (D 998 (C [59,621,238,877,998,356,603]) (C [59,621,238,1003,235,356,603])) (D 998 (C [59,621,238,877,998,608,316]) (C [59,621,238,1003,235,608,316]))))) (D 311 (D 742 (D 580 (D 603 (D 998 (C [621,490,247,998,356,603,59]) (C [621,490,1003,235,356,603,59])) (D 998 (C [621,490,247,998,608,589,59]) (C [621,490,1003,235,608,589,59]))) (D 603 (D 998 (C [621,490,247,998,356,603,59]) (C [621,490,1003,235,356,603,59])) (D 998 (C [621,490,247,998,608,589,59]) (C [621,490,1003,235,608,589,59])))) (C [29,311,621,490,247,746,76])) (D 580 (D 742 (D 603 (D 998 (C [59,621,490,247,998,356,603]) (C [59,621,490,1003,235,356,603])) (D 998 (C [59,621,490,247,998,608,316]) (C [59,621,490,1003,235,608,316]))) (C [59,621,490,247,746,580,316])) (D 603 (D 998 (C [59,621,490,247,998,356,603]) (C [59,621,490,1003,235,356,603])) (D 998 (C [59,621,490,247,998,608,316]) (C [59,621,490,1003,235,608,316]))))))),
  (28051919541313, (D 621 (D 603 (C [59,621,490,1003,235,356,603]) (C [59,621,490,1003,235,608,589])) (D 603 (C [117,490,1003,235,356,603,626]) (C [117,490,1003,235,608,589,626])))),
  (25921615762497, (D 994 (C [59,621,994,730,235,608,589]) (D 998 (C [59,621,490,877,998,608,589]) (C [59,621,490,1003,235,608,589])))),
  (28120639018049, (D 621 (D 994 (C [59,621,994,730,235,608,589]) (C [59,621,490,1003,235,608,589])) (D 994 (C [117,994,730,235,608,589,626]) (C [117,490,1003,235,608,589,626])))),
  (30319662273601, (D 617 (C [235,608,617,878,369,994,730]) (D 621 (C [59,621,994,730,235,608,589]) (C [235,608,589,626,369,994,730])))),
  (26025768719425, (D 589 (C [59,621,490,1003,872,342,589]) (D 594 (D 311 (D 603 (C [621,490,1003,872,594,603,59]) (C [29,311,607,224,177,459,76])) (C [59,621,490,1003,872,594,316])) (C [621,490,1003,872,342,715,598])))),
  (26027916203073, (D 238 (D 311 (C [29,311,621,238,177,459,76]) (D 580 (C [59,621,238,177,459,580,316]) (D 872 (D 589 (C [59,621,238,1003,872,342,589]) (C [59,621,238,1003,872,594,316])) (D 589 (C [59,621,238,877,221,342,589]) (C [59,621,238,877,221,594,316]))))) (D 872 (D 589 (C [59,621,490,247,872,342,589]) (D 311 (D 603 (C [621,490,247,872,594,603,59]) (C [29,311,607,224,177,459,76])) (C [59,621,490,247,872,594,316]))) (D 589 (C [59,621,490,877,221,342,589]) (D 311 (D 603 (C [621,490,877,221,594,603,59]) (C [29,311,607,224,177,459,76])) (C [59,621,490,877,221,594,316])))))),
  (28226939458625, (D 621 (D 589 (C [59,621,490,877,221,342,589]) (D 603 (C [59,621,490,877,221,594,603]) (D 311 (C [29,311,607,224,177,459,76]) (C [59,621,490,877,221,594,316])))) (D 589 (C [117,490,877,221,342,589,626]) (D 603 (C [117,490,877,221,594,603,626]) (D 311 (C [29,311,607,224,177,459,76]) (C [117,490,877,221,594,316,626])))))),
  (26030063686721, (D 238 (D 311 (C [29,311,621,238,177,459,76]) (D 868 (C [59,621,868,716,221,594,316]) (D 872 (C [59,621,238,1003,872,594,316]) (C [59,621,238,877,221,594,316])))) (D 464 (D 311 (D 603 (D 868 (C [621,868,464,221,594,603,59]) (D 872 (C [621,490,247,872,594,603,59]) (C [621,490,877,221,594,603,59]))) (C [29,311,607,224,177,459,76])) (D 868 (C [59,621,868,464,221,594,316]) (D 872 (C [59,621,490,247,872,594,316]) (C [59,621,490,877,221,594,316])))) (D 311 (D 603 (D 868 (C [621,868,716,221,594,603,59]) (D 872 (C [621,490,247,872,594,603,59]) (C [621,490,877,221,594,603,59]))) (C [29,311,607,224,177,459,76])) (D 868 (C [59,621,868,716,221,594,316]) (D 872 (C [59,621,490,247,872,594,316]) (C [59,621,490,877,221,594,316]))))))),
  (28229086942273, (D 868 (D 464 (D 621 (D 311 (C [29,311,621,868,464,459,76]) (C [59,621,868,464,221,594,316])) (D 603 (C [117,868,464,221,594,603,626]) (D 311 (C [29,311,607,224,177,459,76]) (C [117,868,464,221,594,316,626])))) (D 621 (D 603 (C [59,621,868,716,221,594,603]) (D 311 (C [29,311,607,224,177,459,76]) (C [59,607,224,177,473,594,316]))) (D 603 (C [117,868,716,221,594,603,626]) (D 311 (C [29,311,607,224,177,459,76]) (C [59,607,224,177,473,594,316]))))) (D 464 (D 621 (D 603 (C [59,621,490,877,221,594,603]) (D 311 (C [29,311,607,224,177,459,76]) (C [59,621,490,877,221,594,316]))) (D 603 (C [117,490,877,221,594,603,626]) (D 311 (C [29,311,607,224,177,459,76]) (C [117,490,877,221,594,316,626])))) (D 621 (D 603 (C [59,621,490,877,221,594,603]) (D 311 (C [29,311,607,224,177,459,76]) (C [59,607,224,177,473,594,316]))) (D 603 (C [117,490,877,221,594,603,626]) (D 311 (C [29,311,607,224,177,459,76]) (C [59,607,224,177,473,594,316]))))))),
  (30428110197825, (D 617 (C [221,594,617,1004,369,868,716]) (D 621 (D 603 (C [59,621,868,716,221,594,603]) (D 311 (C [29,311,607,224,177,459,76]) (C [59,621,868,716,221,594,316]))) (D 603 (C [221,594,603,626,369,868,716]) (D 311 (C [29,311,607,224,177,459,76]) (C [221,594,316,626,369,868,716])))))),
  (26987875996737, (D 858 (C [250,749,996,858,342,589,871]) (D 862 (C [102,489,862,871,250,749,996]) (C [102,867,589,871,250,749,996])))),
  (27056595473473, (D 85 (D 492 (C [62,85,871,250,749,492,445]) (D 858 (D 996 (C [85,871,250,749,996,858,342]) (C [85,871,250,1001,737,858,342])) (D 996 (C [85,871,250,749,996,102,867]) (C [85,871,250,1001,737,102,867])))) (D 858 (D 996 (C [90,589,871,250,749,996,858]) (C [90,589,871,250,1001,737,858])) (D 996 (C [589,871,250,749,996,102,867]) (C [589,871,250,1001,737,102,867])))))
]

private theorem pass47 : block47.all approved = true := by decide +kernel

private def block48 : List (Nat × Cert) := [
  (29255618729025, (D 871 (D 858 (C [250,1001,737,858,342,589,871]) (C [102,867,589,871,250,1001,737])) (D 858 (C [115,250,1001,737,858,342,876]) (C [102,867,876,115,250,1001,737])))),
  (27194034426945, (D 996 (C [250,749,996,858,342,589,871]) (D 1001 (C [250,1001,737,858,342,589,871]) (C [342,589,871,1006,476,737,858])))),
  (29393057682497, (D 871 (D 1001 (C [250,1001,737,858,342,589,871]) (C [1006,476,737,858,342,589,871])) (D 1001 (C [115,250,1001,737,858,342,876]) (C [115,1006,476,737,858,342,876])))),
  (28054101627969, (D 855 (C [117,490,1003,235,356,855,878]) (D 860 (C [117,490,1003,235,860,722,878]) (C [117,490,1003,865,223,722,878])))),
  (28122821104705, (D 994 (D 860 (C [117,994,604,235,860,722,878]) (C [117,994,604,865,223,722,878])) (D 860 (C [117,490,1003,235,860,722,878]) (C [117,490,1003,865,223,722,878])))),
  (30321844360257, (D 478 (D 113 (C [62,113,752,369,994,478,445]) (D 860 (D 869 (C [117,994,478,235,860,869,752]) (C [117,994,478,235,860,722,878])) (D 869 (C [117,994,478,865,223,869,752]) (C [117,994,478,865,223,722,878])))) (D 860 (D 869 (C [860,869,752,369,994,604,235]) (C [860,722,878,369,994,604,235])) (D 869 (C [223,869,752,369,994,604,865]) (C [223,722,878,369,994,604,865]))))),
  (28260260058177, (D 994 (C [100,865,223,722,878,117,994]) (D 999 (C [100,865,223,722,878,999,357]) (C [865,223,722,878,117,490,1003])))),
  (30459283313729, (D 869 (D 994 (C [100,865,223,869,752,369,994]) (C [100,865,223,869,752,999,357])) (D 994 (C [100,865,223,722,878,369,994]) (C [100,865,223,722,878,999,357])))),
  (29257766212673, (D 858 (C [115,250,1001,737,858,342,876]) (D 863 (C [115,250,1001,863,221,342,876]) (C [102,867,876,115,250,1001,737])))),
  (29395205166145, (D 1001 (D 858 (C [115,250,1001,737,858,342,876]) (C [115,250,1001,863,221,342,876])) (D 858 (C [115,1006,476,737,858,342,876]) (C [115,1006,476,863,221,342,876])))),
  (29463924642881, (D 997 (C [103,476,863,221,342,876,997]) (D 1001 (C [863,221,342,876,115,250,1001]) (C [476,863,221,342,876,115,1006])))),
  (30323991843905, (D 856 (C [88,475,869,752,369,994,856]) (D 860 (C [869,752,369,994,604,235,860]) (C [475,869,752,369,994,604,865])))),
  (30461430797377, (D 592 (D 856 (D 994 (C [88,475,869,752,369,994,856]) (C [88,475,869,752,999,357,856])) (D 994 (C [475,869,752,369,994,100,865]) (C [475,869,752,999,357,100,865]))) (D 238 (C [869,752,369,238,177,445,601]) (D 856 (D 994 (C [88,475,869,248,369,994,856]) (C [88,475,869,248,999,357,856])) (D 994 (C [475,869,248,369,994,100,865]) (C [475,869,248,999,357,100,865])))))),
  (30530150274113, (D 994 (C [88,475,869,752,369,994,856]) (D 999 (C [88,475,869,752,999,735,856]) (C [88,475,869,1004,236,735,856])))),
  (27128569730113, (D 71 (D 1001 (D 718 (C [71,745,250,1001,870,718,328]) (D 722 (C [745,250,1001,870,88,475,722]) (C [71,745,250,1001,870,88,727]))) (C [62,71,745,1006,224,177,445])) (D 592 (D 367 (D 1001 (C [29,367,250,1001,870,592,62]) (C [29,367,1006,224,177,445,62])) (D 718 (C [76,575,745,250,371,870,718]) (D 722 (C [745,250,371,870,88,475,722]) (C [575,745,250,371,870,88,727])))) (D 367 (D 1001 (D 718 (C [29,367,250,1001,870,718,76]) (D 722 (C [250,1001,870,88,475,722,745]) (C [250,1001,870,88,727,575,745]))) (C [29,367,1006,224,177,445,62])) (D 718 (C [76,575,745,250,371,870,718]) (D 722 (C [745,250,371,870,88,475,722]) (C [575,745,250,371,870,88,727]))))))),
  (27130717213761, (D 71 (D 1001 (D 492 (C [62,71,745,250,1001,492,445]) (D 718 (D 870 (C [71,745,250,1001,870,718,328]) (C [71,745,250,875,856,718,328])) (D 870 (C [71,745,250,1001,870,88,727]) (C [71,745,250,875,856,88,727])))) (C [62,71,745,1006,224,177,445])) (D 718 (D 870 (D 367 (D 1001 (C [29,367,250,1001,870,718,76]) (C [29,367,1006,224,177,445,62])) (C [76,575,745,250,371,870,718])) (C [76,575,745,250,875,856,718])) (D 870 (D 367 (D 1001 (C [250,1001,870,88,727,575,745]) (C [29,367,1006,224,177,445,62])) (C [575,745,250,371,870,88,727])) (C [575,745,250,875,856,88,727])))))
]

private theorem pass48 : block48.all approved = true := by decide +kernel

private def block49 : List (Nat × Cert) := [
  (29329740469313, (D 745 (D 718 (C [250,875,856,718,328,575,745]) (C [88,727,575,745,250,875,856])) (D 718 (C [115,250,875,856,718,328,750]) (C [88,727,750,115,250,875,856])))),
  (27201584174145, (D 996 (D 367 (D 875 (C [250,875,996,732,328,575,745]) (C [29,367,880,210,177,445,62])) (C [250,371,996,732,328,575,745])) (D 1001 (C [250,1001,863,732,328,575,745]) (C [328,575,745,1006,476,863,732])))),
  (29400607429697, (D 745 (D 1001 (C [250,1001,863,732,328,575,745]) (C [1006,476,863,732,328,575,745])) (D 1001 (C [115,250,1001,863,732,328,750]) (C [115,1006,476,863,732,328,750])))),
  (28227041170497, (D 715 (C [117,490,877,221,342,715,752]) (D 720 (C [117,490,877,221,720,729,752]) (C [117,490,877,725,209,729,752])))),
  (28229188654145, (D 868 (D 720 (C [117,868,590,221,720,729,752]) (C [117,868,590,725,209,729,752])) (D 720 (C [117,490,877,221,720,729,752]) (C [117,490,877,725,209,729,752])))),
  (30428211909697, (D 464 (D 113 (C [62,113,1004,369,868,464,445]) (D 720 (D 743 (C [117,868,464,221,720,743,1004]) (C [117,868,464,221,720,729,752])) (D 743 (C [117,868,464,725,209,743,1004]) (C [117,868,464,725,209,729,752])))) (D 720 (D 743 (C [720,743,1004,369,868,590,221]) (C [720,729,752,369,868,590,221])) (D 743 (C [209,743,1004,369,868,590,725]) (C [209,729,752,369,868,590,725]))))),
  (28266769617985, (D 994 (C [100,739,209,715,752,117,994]) (D 999 (C [100,739,209,715,752,999,357]) (C [739,209,715,752,117,490,1003])))),
  (30465792873537, (D 743 (D 994 (C [100,739,209,743,878,369,994]) (C [100,739,209,743,878,999,357])) (D 994 (C [100,739,209,715,752,369,994]) (C [100,739,209,715,752,999,357])))),
  (29329807578177, (D 718 (C [115,250,875,856,718,328,750]) (D 723 (C [115,250,875,723,207,328,750]) (C [88,727,750,115,250,875,856])))),
  (29400674538561, (D 1001 (D 732 (C [115,250,1001,863,732,328,750]) (C [115,250,1001,737,207,328,750])) (D 732 (C [115,1006,476,863,732,328,750]) (C [115,1006,476,737,207,328,750])))),
  (29469394015297, (D 997 (C [103,476,737,207,328,750,997]) (D 1001 (C [737,207,328,750,115,250,1001]) (C [476,737,207,328,750,115,1006])))),
  (30428279018561, (D 716 (C [74,461,743,1004,369,868,716]) (D 720 (C [743,1004,369,868,590,221,720]) (C [461,743,1004,369,868,590,725])))),
  (30465859982401, (D 578 (D 730 (D 994 (C [74,461,743,878,369,994,730]) (C [74,461,743,878,999,357,730])) (D 994 (C [461,743,878,369,994,100,739]) (C [461,743,878,999,357,100,739]))) (D 238 (C [743,878,369,238,177,445,587]) (D 730 (D 994 (C [74,461,743,248,369,994,730]) (C [74,461,743,248,999,357,730])) (D 994 (C [461,743,248,369,994,100,739]) (C [461,743,248,999,357,100,739])))))),
  (30534579459137, (D 994 (C [74,461,743,878,369,994,730]) (D 999 (D 353 (D 861 (C [861,730,74,461,743,878,999]) (C [29,353,866,210,177,445,62])) (C [74,461,743,878,999,357,730])) (D 353 (D 861 (C [236,861,730,74,461,743,1004]) (C [29,353,866,210,177,445,62])) (C [74,461,743,1004,236,357,730]))))),
  (24927261692993, (D 717 (C [114,879,223,596,717,754,371]) (D 722 (C [114,879,223,722,206,754,371]) (C [114,879,727,449,206,754,371])))),
  (24929409176641, (D 722 (D 870 (C [88,475,722,206,754,371,870]) (C [475,722,206,754,371,114,879])) (D 870 (C [88,727,449,206,754,371,870]) (C [727,449,206,754,371,114,879]))))
]

private theorem pass49 : block49.all approved = true := by decide +kernel

private def block50 : List (Nat × Cert) := [
  (27128432432193, (D 722 (D 745 (C [88,475,722,745,250,623,870]) (C [88,475,722,206,754,623,870])) (D 745 (C [88,727,449,745,250,623,870]) (C [88,727,449,206,754,623,870])))),
  (24931556660289, (D 870 (C [88,727,449,206,754,371,870]) (D 875 (C [88,727,449,206,754,875,597]) (C [727,449,206,754,371,114,879])))),
  (27130579915841, (D 870 (D 745 (C [88,727,449,745,250,623,870]) (C [88,727,449,206,754,623,870])) (D 745 (C [88,727,449,745,250,875,597]) (C [88,727,449,206,754,875,597])))),
  (29329603171393, (D 745 (C [88,727,449,745,250,875,597]) (D 750 (C [88,727,750,115,250,875,597]) (C [88,727,449,206,754,875,597])))),
  (26025733133377, (D 715 (C [73,747,490,1003,872,342,715]) (D 720 (C [73,747,490,1003,872,720,582]) (C [747,490,1003,872,342,463,724])))),
  (26027880617025, (D 715 (D 872 (C [73,747,490,1003,872,342,715]) (C [73,747,490,877,221,342,715])) (D 872 (C [73,747,490,1003,872,720,582]) (C [73,747,490,877,221,720,582])))),
  (28226903872577, (D 715 (D 747 (C [73,747,490,877,221,342,715]) (C [117,490,877,221,342,715,752])) (D 747 (C [73,747,490,877,221,720,582]) (C [117,490,877,221,720,582,752])))),
  (26030028100673, (D 868 (C [73,747,868,464,221,720,582]) (D 872 (C [73,747,490,1003,872,720,582]) (C [73,747,490,877,221,720,582])))),
  (28229051356225, (D 325 (D 747 (D 868 (C [747,868,464,221,720,582,73]) (C [747,490,877,221,720,582,73])) (D 868 (C [117,868,464,221,720,582,752]) (C [117,490,877,221,720,582,752]))) (D 854 (C [311,607,854,464,221,720,330]) (D 747 (D 868 (C [73,747,868,464,221,720,330]) (C [73,747,490,877,221,720,330])) (D 868 (C [117,868,464,221,720,330,752]) (C [117,490,877,221,720,330,752])))))),
  (30428074611777, (D 743 (C [221,720,743,1004,369,868,464]) (D 747 (C [73,747,868,464,221,720,582]) (C [221,720,582,752,369,868,464])))),
  (27128566649921, (D 718 (C [250,623,870,718,328,449,745]) (D 722 (C [88,475,722,745,250,623,870]) (C [88,727,449,745,250,623,870])))),
  (27130714133569, (D 718 (D 870 (C [250,623,870,718,328,449,745]) (C [250,875,597,718,328,449,745])) (D 870 (C [88,727,449,745,250,623,870]) (C [88,727,449,745,250,875,597])))),
  (29329737389121, (D 718 (D 745 (C [250,875,597,718,328,449,745]) (C [115,250,875,597,718,328,750])) (D 745 (C [88,727,449,745,250,875,597]) (C [88,727,750,115,250,875,597])))),
  (27201581093953, (D 996 (C [250,623,996,732,328,449,745]) (D 1001 (C [250,1001,863,732,328,449,745]) (C [328,449,745,1006,476,863,732])))),
  (29400604349505, (D 71 (D 224 (D 580 (D 607 (D 745 (D 1001 (C [863,732,328,71,745,250,1001]) (C [224,863,732,328,71,745,1006])) (D 1001 (C [863,732,328,750,115,250,1001]) (C [224,863,732,328,750,115,1006]))) (D 745 (D 1001 (C [71,745,250,1001,611,732,328]) (C [71,745,1006,224,611,732,328])) (D 1001 (C [115,250,1001,611,732,328,750]) (C [115,1006,224,611,732,328,750])))) (D 607 (C [607,224,863,732,328,71,584]) (D 745 (D 1001 (C [71,745,250,1001,611,732,328]) (C [71,745,1006,224,611,732,328])) (D 1001 (C [115,250,1001,611,732,328,750]) (C [115,1006,224,611,732,328,750]))))) (D 580 (D 607 (D 745 (D 1001 (C [233,732,328,71,745,250,1001]) (C [233,732,328,71,745,1006,476])) (D 1001 (C [233,732,328,750,115,250,1001]) (C [233,732,328,750,115,1006,476]))) (D 745 (D 1001 (C [233,732,328,71,745,250,1001]) (C [233,732,328,71,745,1006,476])) (D 1001 (C [233,732,328,750,115,250,1001]) (C [233,732,328,750,115,1006,476])))) (C [593,210,233,732,328,71,584]))) (D 224 (D 607 (C [29,311,607,224,863,732,76]) (D 580 (D 745 (D 1001 (C [76,449,745,250,1001,611,732]) (C [76,449,745,1006,224,611,732])) (D 1001 (C [76,750,115,250,1001,611,732]) (C [76,750,115,1006,224,611,732]))) (D 745 (D 1001 (C [76,449,745,250,1001,611,732]) (C [76,449,745,1006,224,611,732])) (D 1001 (C [76,750,115,250,1001,611,732]) (C [76,750,115,1006,224,611,732]))))) (C [29,311,593,210,233,732,76])))),
  (28227038090305, (D 715 (C [117,490,877,221,342,715,752]) (D 720 (C [117,490,877,221,720,582,752]) (C [117,490,877,725,209,582,752]))))
]

private theorem pass50 : block50.all approved = true := by decide +kernel

private def block51 : List (Nat × Cert) := [
  (28229185573953, (D 720 (D 868 (C [117,868,464,221,720,582,752]) (C [117,490,877,221,720,582,752])) (D 868 (C [117,868,464,725,209,582,752]) (C [117,490,877,725,209,582,752])))),
  (30428208829505, (D 621 (D 86 (D 720 (D 743 (C [868,86,221,720,743,1004,369]) (C [868,86,221,720,582,752,369])) (D 743 (C [868,86,725,209,743,1004,369]) (C [868,86,725,209,582,752,369]))) (C [29,311,621,868,464,221,90])) (D 720 (D 743 (C [743,626,369,868,464,221,720]) (C [582,752,369,868,464,221,720])) (D 743 (C [209,743,626,369,868,464,725]) (C [209,582,752,369,868,464,725]))))),
  (28266766537793, (D 994 (C [100,739,209,582,752,117,994]) (D 999 (C [100,739,209,582,752,999,357]) (C [739,209,582,752,117,490,1003])))),
  (30465789793345, (D 451 (D 478 (D 743 (D 994 (C [100,739,209,743,878,369,994]) (C [100,739,209,743,878,999,357])) (D 994 (C [100,739,209,582,752,369,994]) (C [100,739,209,582,752,999,357]))) (C [100,739,209,582,451,488,357])) (D 478 (D 743 (D 994 (C [100,739,209,743,878,369,994]) (C [100,739,209,743,878,999,357])) (D 994 (C [100,739,209,582,752,369,994]) (C [100,739,209,582,752,999,357]))) (D 743 (D 994 (C [100,739,209,743,878,369,994]) (C [100,739,209,743,878,999,357])) (D 994 (C [100,739,209,582,752,369,994]) (C [100,739,209,582,752,999,357])))))),
  (29329804497985, (D 718 (C [115,250,875,597,718,328,750]) (D 723 (C [115,250,875,723,207,328,750]) (C [88,727,750,115,250,875,597])))),
  (29400671458369, (D 732 (D 1001 (C [115,250,1001,863,732,328,750]) (C [115,1006,476,863,732,328,750])) (D 1001 (C [115,250,1001,737,207,328,750]) (C [115,1006,476,737,207,328,750])))),
  (29469390935105, (D 997 (C [103,476,737,207,328,750,997]) (D 1001 (C [737,207,328,750,115,250,1001]) (C [476,737,207,328,750,115,1006])))),
  (30428275938369, (D 716 (C [74,461,743,1004,369,868,716]) (D 720 (C [743,1004,369,868,464,221,720]) (C [461,743,1004,369,868,464,725])))),
  (30465856902209, (D 621 (D 730 (D 994 (C [994,730,74,461,743,878,369]) (C [74,461,743,878,999,357,730])) (D 994 (C [994,100,739,461,743,878,369]) (C [461,743,878,999,357,100,739]))) (D 205 (C [593,210,205,74,461,743,626]) (D 730 (D 994 (C [74,209,743,626,369,994,730]) (C [74,209,743,626,999,357,730])) (D 994 (C [209,743,626,369,994,100,739]) (C [209,743,626,999,357,100,739])))))),
  (30534576378945, (D 994 (C [74,461,743,878,369,994,730]) (D 999 (C [74,461,743,878,999,609,730]) (C [74,461,743,1004,236,609,730])))),
  (24927329883201, (D 591 (C [114,879,223,470,591,628,371]) (D 596 (C [114,879,223,596,192,628,371]) (C [114,879,601,582,192,628,371])))),
  (24929477366849, (D 870 (D 596 (D 219 (D 718 (C [29,297,481,224,219,718,76]) (C [88,727,596,192,628,371,870])) (C [88,223,596,192,628,371,870])) (C [88,601,582,192,628,371,870])) (D 596 (D 219 (D 718 (C [29,297,481,224,219,718,76]) (C [727,596,192,628,371,114,879])) (C [223,596,192,628,371,114,879])) (C [601,582,192,628,371,114,879])))),
  (27128500622401, (D 619 (D 596 (D 219 (D 718 (C [29,297,481,224,219,718,76]) (C [88,727,596,619,250,497,870])) (C [88,223,596,619,250,497,870])) (C [88,601,582,619,250,497,870])) (D 596 (D 219 (D 718 (C [29,297,481,224,219,718,76]) (C [88,727,596,192,628,497,870])) (C [88,223,596,192,628,497,870])) (C [88,601,582,192,628,497,870])))),
  (24931624850497, (D 870 (C [88,601,582,192,628,371,870]) (D 875 (C [88,601,582,192,628,875,471]) (C [601,582,192,628,371,114,879])))),
  (27130648106049, (D 870 (D 619 (C [88,601,582,619,250,497,870]) (C [88,601,582,192,628,497,870])) (D 619 (C [88,601,582,619,250,875,471]) (C [88,601,582,192,628,875,471])))),
  (29329671361601, (D 619 (C [88,601,582,619,250,875,471]) (D 624 (C [88,601,624,115,250,875,471]) (C [88,601,582,192,628,875,471]))))
]

private theorem pass51 : block51.all approved = true := by decide +kernel

private def block52 : List (Nat × Cert) := [
  (26025768817729, (D 85 (D 311 (D 238 (D 589 (C [621,238,1003,872,342,589,59]) (D 594 (C [621,238,1003,872,594,442,59]) (C [621,238,1003,872,342,85,598]))) (D 468 (D 742 (D 589 (C [247,872,342,589,59,621,742]) (D 594 (C [247,872,594,442,59,621,742]) (C [247,872,342,85,598,621,742]))) (C [29,297,481,224,247,746,76])) (C [481,224,247,872,342,85,472]))) (D 238 (D 589 (C [59,621,238,1003,872,342,589]) (D 594 (C [59,621,238,1003,872,594,316]) (C [621,238,1003,872,342,85,598]))) (D 468 (D 742 (D 589 (C [247,872,342,589,59,621,742]) (D 594 (C [247,872,594,316,59,621,742]) (C [247,872,342,85,598,621,742]))) (C [29,297,481,224,247,746,76])) (C [481,224,247,872,342,85,472])))) (D 238 (D 589 (C [59,621,238,1003,872,90,589]) (D 594 (C [59,621,238,1003,872,594,442]) (C [621,238,1003,872,90,715,598]))) (C [29,297,481,224,247,872,90])))),
  (26027916301377, (D 589 (D 311 (D 872 (D 742 (C [621,742,1003,872,342,589,59]) (D 238 (C [29,311,621,238,1003,746,76]) (C [29,297,481,224,247,746,76]))) (D 742 (C [621,742,877,221,342,589,59]) (D 238 (C [621,238,877,221,342,589,59]) (C [29,297,481,224,247,746,76])))) (D 872 (D 742 (C [59,621,742,1003,872,342,589]) (D 238 (C [59,621,238,1003,872,342,589]) (C [29,297,481,224,247,746,76]))) (D 742 (C [59,621,742,877,221,342,589]) (D 238 (C [59,621,238,877,221,342,589]) (C [29,297,481,224,247,746,76]))))) (D 311 (D 872 (D 742 (C [621,742,1003,872,594,442,59]) (D 238 (C [29,311,621,238,1003,746,76]) (C [29,297,481,224,247,746,76]))) (D 742 (C [621,742,877,221,594,442,59]) (D 238 (C [621,238,877,221,594,442,59]) (C [29,297,481,224,247,746,76])))) (D 872 (D 238 (C [59,621,238,1003,872,594,316]) (C [297,481,224,247,872,594,316])) (D 742 (C [59,621,742,877,221,594,316]) (D 238 (C [59,621,238,877,221,594,316]) (C [29,297,481,224,247,746,76]))))))),
  (28226939556929, (D 589 (D 621 (C [59,621,742,877,221,342,589]) (C [117,742,877,221,342,589,626])) (D 621 (C [59,621,742,877,221,594,442]) (C [117,742,877,221,594,442,626])))),
  (26030063785025, (D 868 (C [59,621,868,716,221,594,442]) (D 872 (D 742 (C [59,621,742,1003,872,594,442]) (D 238 (C [59,621,238,1003,872,594,442]) (C [29,297,481,224,247,746,76]))) (D 742 (C [59,621,742,877,221,594,442]) (D 238 (C [59,621,238,877,221,594,442]) (C [29,297,481,224,247,746,76])))))),
  (28229087040577, (D 311 (D 621 (D 868 (C [621,868,716,221,594,442,59]) (C [621,742,877,221,594,442,59])) (D 868 (C [117,868,716,221,594,442,626]) (C [117,742,877,221,594,442,626]))) (D 854 (C [297,481,854,716,221,594,316]) (D 621 (D 868 (C [59,621,868,716,221,594,316]) (C [59,621,742,877,221,594,316])) (D 868 (C [117,868,716,221,594,316,626]) (C [117,742,877,221,594,316,626])))))),
  (30428110296129, (D 617 (C [221,594,617,1004,369,868,716]) (D 621 (C [59,621,868,716,221,594,442]) (C [221,594,442,626,369,868,716])))),
  (27128569828417, (D 718 (C [250,497,870,718,328,575,745]) (D 722 (D 219 (D 592 (C [29,297,481,224,219,592,62]) (C [88,601,722,745,250,497,870])) (C [88,223,722,745,250,497,870])) (C [88,727,575,745,250,497,870])))),
  (27130717312065, (D 718 (D 870 (C [250,497,870,718,328,575,745]) (C [250,875,471,718,328,575,745])) (D 870 (C [88,727,575,745,250,497,870]) (C [88,727,575,745,250,875,471])))),
  (29329740567617, (D 718 (D 745 (C [250,875,471,718,328,575,745]) (C [115,250,875,471,718,328,750])) (D 745 (C [88,727,575,745,250,875,471]) (C [88,727,750,115,250,875,471])))),
  (27201584272449, (D 996 (C [250,497,996,732,328,575,745]) (D 1001 (C [250,1001,863,732,328,575,745]) (D 224 (C [224,863,732,328,575,745,1006]) (D 602 (C [233,732,328,575,745,1006,602]) (C [29,297,467,210,233,606,62])))))),
  (29400607528001, (D 71 (D 745 (D 1001 (C [71,745,250,1001,863,732,328]) (D 224 (C [71,745,1006,224,863,732,328]) (D 602 (C [233,732,328,71,745,1006,602]) (C [29,297,467,210,233,606,62])))) (D 1001 (C [115,250,1001,863,732,328,750]) (D 224 (C [115,1006,224,863,732,328,750]) (D 602 (C [233,732,328,750,115,1006,602]) (C [29,297,467,210,233,606,62]))))) (D 224 (D 481 (C [29,297,481,224,863,732,76]) (D 745 (D 1001 (C [76,575,745,250,1001,485,732]) (C [76,575,745,1006,224,485,732])) (D 1001 (C [76,750,115,250,1001,485,732]) (C [76,750,115,1006,224,485,732])))) (C [29,297,467,210,233,732,76])))),
  (28227041268801, (D 715 (C [117,616,877,221,342,715,752]) (D 720 (C [117,616,877,221,720,456,752]) (C [117,616,877,725,209,456,752])))),
  (28229188752449, (D 720 (D 868 (C [117,868,590,221,720,456,752]) (C [117,616,877,221,720,456,752])) (D 868 (C [117,868,590,725,209,456,752]) (C [117,616,877,725,209,456,752])))),
  (30428212008001, (D 495 (D 86 (D 720 (D 743 (C [868,86,221,720,743,1004,369]) (C [868,86,221,720,456,752,369])) (D 743 (C [868,86,725,209,743,1004,369]) (C [868,86,725,209,456,752,369]))) (C [29,297,495,868,590,221,90])) (D 720 (D 743 (C [743,500,369,868,590,221,720]) (C [456,752,369,868,590,221,720])) (D 743 (C [209,743,500,369,868,590,725]) (C [209,456,752,369,868,590,725]))))),
  (28266769716289, (D 994 (C [100,739,209,456,752,117,994]) (D 999 (C [100,739,209,456,752,999,357]) (C [739,209,456,752,117,616,1003])))),
  (30465792971841, (D 994 (D 743 (C [100,739,209,743,878,369,994]) (C [100,739,209,456,752,369,994])) (D 743 (C [100,739,209,743,878,999,357]) (C [100,739,209,456,752,999,357]))))
]

private theorem pass52 : block52.all approved = true := by decide +kernel

private def block53 : List (Nat × Cert) := [
  (29329807676481, (D 718 (C [115,250,875,471,718,328,750]) (D 723 (C [115,250,875,723,207,328,750]) (C [88,727,750,115,250,875,471])))),
  (29400674636865, (D 732 (D 1001 (C [115,250,1001,863,732,328,750]) (D 602 (C [115,1006,602,863,732,328,750]) (D 224 (C [115,1006,224,863,732,328,750]) (C [29,297,467,210,233,606,62])))) (D 1001 (C [115,250,1001,737,207,328,750]) (D 602 (C [115,1006,602,737,207,328,750]) (D 224 (C [115,1006,224,737,207,328,750]) (C [29,297,467,210,233,606,62])))))),
  (29469394113601, (D 997 (C [103,602,737,207,328,750,997]) (D 1001 (C [737,207,328,750,115,250,1001]) (C [602,737,207,328,750,115,1006])))),
  (30428279116865, (D 716 (D 205 (D 578 (C [29,297,481,224,205,578,62]) (C [74,587,743,1004,369,868,716])) (C [74,209,743,1004,369,868,716])) (D 720 (C [720,743,1004,369,868,590,221]) (D 205 (D 578 (C [29,297,481,224,205,578,62]) (C [587,743,1004,369,868,590,725])) (C [209,743,1004,369,868,590,725]))))),
  (30465860080705, (D 994 (D 495 (D 730 (D 578 (C [29,297,495,994,730,578,62]) (C [994,730,74,587,743,878,369])) (D 205 (D 578 (C [29,297,467,210,205,578,62]) (C [587,743,878,369,994,100,739])) (C [994,100,739,209,743,878,369]))) (D 730 (D 205 (D 578 (C [29,297,467,210,205,578,62]) (C [74,587,743,500,369,994,730])) (C [74,209,743,500,369,994,730])) (D 205 (D 578 (C [29,297,467,210,205,578,62]) (C [587,743,500,369,994,100,739])) (C [209,743,500,369,994,100,739])))) (D 495 (D 730 (D 205 (D 578 (C [29,297,467,210,205,578,62]) (C [74,587,743,878,999,357,730])) (C [74,209,743,878,999,357,730])) (D 205 (D 578 (C [29,297,467,210,205,578,62]) (C [587,743,878,999,357,100,739])) (C [209,743,878,999,357,100,739]))) (D 730 (D 205 (D 578 (C [29,297,467,210,205,578,62]) (C [467,210,205,74,587,743,500])) (C [74,209,743,500,999,357,730])) (D 205 (D 578 (C [29,297,467,210,205,578,62]) (C [467,210,205,74,587,743,500])) (C [209,743,500,999,357,100,739])))))),
  (30534579557441, (D 495 (D 861 (D 578 (C [29,297,467,861,730,578,62]) (D 994 (C [730,74,587,743,878,369,994]) (D 999 (C [730,74,587,743,878,999,483]) (C [730,74,587,743,1004,236,483])))) (D 205 (D 578 (C [29,297,467,210,205,578,62]) (D 994 (C [74,587,743,878,369,994,730]) (D 999 (C [74,587,743,878,999,483,730]) (C [74,587,743,1004,236,483,730])))) (D 994 (C [994,730,74,209,743,878,369]) (D 999 (C [74,209,743,878,999,483,730]) (C [74,209,743,1004,236,483,730]))))) (D 861 (D 578 (C [29,297,467,861,730,578,62]) (C [467,861,730,74,587,743,500])) (D 205 (D 578 (C [29,297,467,210,205,578,62]) (C [467,210,205,74,587,743,500])) (D 994 (C [74,209,743,500,369,994,730]) (D 999 (C [74,209,743,500,999,483,730]) (C [74,209,743,1004,236,483,730]))))))),
  (24719023904833, (D 605 (C [114,1005,237,862,605,628,497]) (D 610 (C [114,1005,237,610,192,628,497]) (C [114,1005,615,309,192,628,497])))),
  (24787743381569, (D 591 (D 610 (D 996 (C [102,363,610,192,628,497,996]) (C [363,610,192,628,497,114,1005])) (D 996 (C [102,615,309,192,628,497,996]) (C [615,309,192,628,497,114,1005]))) (D 875 (D 610 (D 996 (C [102,363,610,192,628,497,996]) (C [363,610,192,628,497,114,1005])) (D 996 (C [102,615,309,192,628,497,996]) (C [615,309,192,628,497,114,1005]))) (C [114,879,601,309,192,628,497])))),
  (26986766637121, (D 619 (D 610 (C [102,363,610,619,250,497,996]) (C [102,615,309,619,250,497,996])) (D 610 (C [102,363,610,192,628,497,996]) (C [102,615,309,192,628,497,996])))),
  (24856462858305, (D 996 (C [102,615,309,192,628,497,996]) (D 1001 (C [102,615,309,192,628,1001,863]) (C [615,309,192,628,497,114,1005])))),
  (27055486113857, (D 619 (D 996 (C [102,615,309,619,250,497,996]) (C [102,615,309,619,250,1001,863])) (D 996 (C [102,615,309,192,628,497,996]) (C [102,615,309,192,628,1001,863])))),
  (29254509369409, (D 619 (C [102,615,309,619,250,1001,863]) (D 624 (C [102,615,624,115,250,1001,863]) (C [102,615,309,192,628,1001,863])))),
  (24927329818689, (D 591 (C [114,879,223,855,591,628,497]) (D 596 (C [114,879,223,596,192,628,497]) (C [114,879,601,309,192,628,497])))),
  (24929477302337, (D 596 (D 870 (C [88,349,596,192,628,497,870]) (C [349,596,192,628,497,114,879])) (D 870 (C [88,601,309,192,628,497,870]) (C [601,309,192,628,497,114,879])))),
  (27128500557889, (D 596 (D 619 (C [88,349,596,619,250,497,870]) (C [88,349,596,192,628,497,870])) (D 619 (C [88,601,309,619,250,497,870]) (C [88,601,309,192,628,497,870])))),
  (24931624785985, (D 870 (C [88,601,309,192,628,497,870]) (D 875 (C [88,601,309,192,628,875,856]) (C [601,309,192,628,497,114,879]))))
]

private theorem pass53 : block53.all approved = true := by decide +kernel

private def block54 : List (Nat × Cert) := [
  (27130648041537, (D 619 (D 870 (C [88,601,309,619,250,497,870]) (C [88,601,309,619,250,875,856])) (D 870 (C [88,601,309,192,628,497,870]) (C [88,601,309,192,628,875,856])))),
  (29329671297089, (D 619 (C [88,601,309,619,250,875,856]) (D 624 (C [88,601,624,115,250,875,856]) (C [88,601,309,192,628,875,856])))),
  (25784176842817, (D 603 (C [59,621,364,877,998,482,603]) (D 608 (C [59,621,364,877,998,608,442]) (C [621,364,877,998,482,729,612])))),
  (25852896319553, (D 580 (D 238 (C [59,621,238,163,333,580,442]) (D 742 (D 603 (D 998 (C [59,621,364,247,998,482,603]) (C [59,621,364,1003,235,482,603])) (D 998 (C [59,621,364,247,998,608,442]) (C [59,621,364,1003,235,608,442]))) (C [59,621,364,247,746,580,442]))) (D 603 (D 998 (C [59,621,364,877,998,482,603]) (C [59,621,364,1003,235,482,603])) (D 998 (C [59,621,364,877,998,608,442]) (C [59,621,364,1003,235,608,442]))))),
  (28051919575105, (D 621 (D 603 (C [59,621,364,1003,235,482,603]) (C [59,621,364,1003,235,608,442])) (D 603 (C [117,364,1003,235,482,603,626]) (C [117,364,1003,235,608,442,626])))),
  (25921615796289, (D 994 (C [59,621,994,730,235,608,442]) (D 998 (C [59,621,364,877,998,608,442]) (C [59,621,364,1003,235,608,442])))),
  (28120639051841, (D 621 (D 994 (C [59,621,994,730,235,608,442]) (C [59,621,364,1003,235,608,442])) (D 994 (C [117,994,730,235,608,442,626]) (C [117,364,1003,235,608,442,626])))),
  (30319662307393, (D 617 (C [235,608,617,878,495,994,730]) (D 621 (C [59,621,994,730,235,608,442]) (C [235,608,442,626,495,994,730])))),
  (26025768753217, (D 589 (C [59,621,364,1003,872,468,589]) (D 594 (C [59,621,364,1003,872,594,442]) (C [621,364,1003,872,468,715,598])))),
  (26027916236865, (D 238 (D 580 (C [59,621,238,163,333,580,442]) (D 589 (D 872 (C [59,621,238,1003,872,468,589]) (C [59,621,238,877,221,468,589])) (D 872 (C [59,621,238,1003,872,594,442]) (C [59,621,238,877,221,594,442])))) (D 589 (D 872 (C [59,621,364,247,872,468,589]) (C [59,621,364,877,221,468,589])) (D 872 (C [59,621,364,247,872,594,442]) (C [59,621,364,877,221,594,442]))))),
  (28226939492417, (D 589 (D 621 (C [59,621,364,877,221,468,589]) (C [117,364,877,221,468,589,626])) (D 621 (C [59,621,364,877,221,594,442]) (C [117,364,877,221,594,442,626])))),
  (26030063720513, (D 868 (C [59,621,868,716,221,594,442]) (D 872 (C [59,621,364,1003,872,594,442]) (C [59,621,364,877,221,594,442])))),
  (28229086976065, (D 338 (D 621 (D 868 (C [59,621,868,338,221,594,442]) (C [59,621,364,877,221,594,442])) (D 868 (C [117,868,338,221,594,442,626]) (C [117,364,877,221,594,442,626]))) (D 603 (D 621 (D 868 (C [59,621,868,716,221,594,442]) (C [59,621,364,877,221,594,442])) (D 868 (C [117,868,716,221,594,442,626]) (C [117,364,877,221,594,442,626]))) (C [59,607,224,163,347,594,442])))),
  (30428110231617, (D 617 (C [221,594,617,1004,495,868,716]) (D 621 (C [59,621,868,716,221,594,442]) (C [221,594,442,626,495,868,716])))),
  (26987876030529, (D 858 (C [250,497,996,858,468,589,871]) (D 862 (C [102,363,862,871,250,497,996]) (C [102,867,589,871,250,497,996])))),
  (27056595507265, (D 366 (D 85 (C [62,85,871,250,497,366,319]) (D 337 (D 996 (D 858 (C [90,337,871,250,497,996,858]) (C [337,871,250,497,996,102,867])) (D 858 (C [90,337,871,250,1001,737,858]) (C [337,871,250,1001,737,102,867]))) (C [90,589,871,250,497,366,347]))) (D 996 (D 858 (C [250,497,996,858,468,589,871]) (C [102,867,589,871,250,497,996])) (D 858 (C [250,1001,737,858,468,589,871]) (C [102,867,589,871,250,1001,737])))))
]

private theorem pass54 : block54.all approved = true := by decide +kernel

private def block55 : List (Nat × Cert) := [
  (29255618762817, (D 871 (D 858 (C [250,1001,737,858,468,589,871]) (C [102,867,589,871,250,1001,737])) (D 858 (C [115,250,1001,737,858,468,876]) (C [102,867,876,115,250,1001,737])))),
  (27194034460737, (D 996 (C [250,497,996,858,468,589,871]) (D 1001 (C [250,1001,737,858,468,589,871]) (C [350,737,858,468,589,871,1006])))),
  (29393057716289, (D 871 (D 1001 (C [250,1001,737,858,468,589,871]) (C [1006,350,737,858,468,589,871])) (D 1001 (C [115,250,1001,737,858,468,876]) (C [115,1006,350,737,858,468,876])))),
  (28054101661761, (D 855 (C [117,364,1003,235,482,855,878]) (D 860 (C [117,364,1003,235,860,722,878]) (C [117,364,1003,865,223,722,878])))),
  (28122821138497, (D 495 (D 466 (D 860 (D 994 (C [117,994,604,235,860,722,878]) (C [117,364,1003,235,860,722,878])) (D 994 (C [117,994,604,865,223,722,878]) (C [117,364,1003,865,223,722,878]))) (D 860 (D 994 (C [117,994,604,235,860,470,878]) (C [117,364,1003,235,860,470,878])) (D 994 (C [117,994,604,865,223,470,878]) (C [117,364,1003,865,223,470,878])))) (D 466 (C [117,364,499,466,223,722,878]) (D 860 (D 994 (C [117,994,604,235,860,470,878]) (C [117,364,1003,235,860,470,878])) (D 994 (C [117,994,604,865,223,470,878]) (C [117,364,1003,865,223,470,878])))))),
  (30321844394049, (D 352 (D 113 (C [62,113,752,495,994,352,319]) (D 860 (D 869 (C [117,994,352,235,860,869,752]) (C [117,994,352,235,860,722,878])) (D 869 (C [117,994,352,865,223,869,752]) (C [117,994,352,865,223,722,878])))) (D 860 (D 869 (C [860,869,752,495,994,604,235]) (C [860,722,878,495,994,604,235])) (D 869 (C [223,869,752,495,994,604,865]) (C [223,722,878,495,994,604,865]))))),
  (28260260091969, (D 994 (C [100,865,223,722,878,117,994]) (D 999 (C [100,865,223,722,878,999,483]) (C [865,223,722,878,117,364,1003])))),
  (30459283347521, (D 869 (D 994 (C [100,865,223,869,752,495,994]) (C [100,865,223,869,752,999,483])) (D 994 (C [100,865,223,722,878,495,994]) (C [100,865,223,722,878,999,483])))),
  (29257766246465, (D 858 (C [115,250,1001,737,858,468,876]) (D 863 (C [115,250,1001,863,221,468,876]) (C [102,867,876,115,250,1001,737])))),
  (29395205199937, (D 1001 (D 858 (C [115,250,1001,737,858,468,876]) (C [115,250,1001,863,221,468,876])) (D 858 (C [115,1006,350,737,858,468,876]) (C [115,1006,350,863,221,468,876])))),
  (29463924676673, (D 997 (C [103,350,863,221,468,876,997]) (D 1001 (C [863,221,468,876,115,250,1001]) (C [350,863,221,468,876,115,1006])))),
  (30323991877697, (D 856 (C [88,349,869,752,495,994,856]) (D 860 (C [869,752,495,994,604,235,860]) (C [349,869,752,495,994,604,865])))),
  (30461430831169, (D 592 (D 856 (D 994 (C [88,349,869,752,495,994,856]) (C [88,349,869,752,999,483,856])) (D 994 (C [349,869,752,495,994,100,865]) (C [349,869,752,999,483,100,865]))) (D 238 (C [869,752,495,238,163,319,601]) (D 856 (D 994 (C [88,349,869,248,495,994,856]) (C [88,349,869,248,999,483,856])) (D 994 (C [349,869,248,495,994,100,865]) (C [349,869,248,999,483,100,865])))))),
  (30530150307905, (D 994 (C [88,349,869,752,495,994,856]) (D 999 (C [88,349,869,752,999,483,856]) (C [88,349,869,1004,236,483,856])))),
  (27128569763905, (D 718 (C [250,497,870,718,454,575,745]) (D 722 (C [88,349,722,745,250,497,870]) (C [88,727,575,745,250,497,870])))),
  (27130717247553, (D 71 (D 366 (C [62,71,745,250,497,366,319]) (D 1001 (D 323 (D 718 (D 870 (C [71,745,250,497,870,718,454]) (C [71,745,250,875,856,718,454])) (D 870 (C [71,745,250,497,870,88,727]) (C [71,745,250,875,856,88,727]))) (D 718 (D 870 (C [71,745,250,497,870,718,454]) (C [71,745,250,875,856,718,454])) (D 870 (C [71,745,250,497,870,88,727]) (C [71,745,250,875,856,88,727])))) (C [62,71,745,1006,224,163,319]))) (D 323 (D 366 (D 718 (D 870 (C [76,323,745,250,497,870,718]) (C [76,323,745,250,875,856,718])) (D 870 (C [323,745,250,497,870,88,727]) (C [323,745,250,875,856,88,727]))) (D 718 (D 870 (C [76,323,745,250,497,870,718]) (C [76,323,745,250,875,856,718])) (D 870 (C [323,745,250,497,870,88,727]) (C [323,745,250,875,856,88,727])))) (D 366 (C [76,575,745,250,497,366,333]) (D 1001 (D 718 (D 870 (C [76,575,745,250,497,870,718]) (C [76,575,745,250,875,856,718])) (D 870 (C [575,745,250,497,870,88,727]) (C [575,745,250,875,856,88,727]))) (C [76,575,745,1006,224,163,333]))))))
]

private theorem pass55 : block55.all approved = true := by decide +kernel

private def block56 : List (Nat × Cert) := [
  (29329740503105, (D 745 (D 718 (C [250,875,856,718,454,575,745]) (C [88,727,575,745,250,875,856])) (D 718 (C [115,250,875,856,718,454,750]) (C [88,727,750,115,250,875,856])))),
  (27201584207937, (D 996 (C [250,497,996,732,454,575,745]) (D 1001 (C [250,1001,863,732,454,575,745]) (C [350,863,732,454,575,745,1006])))),
  (29400607463489, (D 745 (D 1001 (C [250,1001,863,732,454,575,745]) (C [1006,350,863,732,454,575,745])) (D 1001 (C [115,250,1001,863,732,454,750]) (C [115,1006,350,863,732,454,750])))),
  (28227041204289, (D 715 (C [117,364,877,221,468,715,752]) (D 720 (C [117,364,877,221,720,729,752]) (C [117,364,877,725,209,729,752])))),
  (28229188687937, (D 452 (D 495 (D 720 (D 868 (C [117,868,590,221,720,729,752]) (C [117,364,877,221,720,729,752])) (D 868 (C [117,868,590,725,209,729,752]) (C [117,364,877,725,209,729,752]))) (C [117,364,499,452,209,729,752])) (D 495 (D 720 (D 868 (C [117,868,590,221,720,456,752]) (C [117,364,877,221,720,456,752])) (D 868 (C [117,868,590,725,209,456,752]) (C [117,364,877,725,209,456,752]))) (D 720 (D 868 (C [117,868,590,221,720,456,752]) (C [117,364,877,221,720,456,752])) (D 868 (C [117,868,590,725,209,456,752]) (C [117,364,877,725,209,456,752])))))),
  (30428211943489, (D 338 (D 113 (C [62,113,1004,495,868,338,319]) (D 720 (D 743 (C [117,868,338,221,720,743,1004]) (C [117,868,338,221,720,729,752])) (D 743 (C [117,868,338,725,209,743,1004]) (C [117,868,338,725,209,729,752])))) (D 720 (D 743 (C [720,743,1004,495,868,590,221]) (C [720,729,752,495,868,590,221])) (D 743 (C [209,743,1004,495,868,590,725]) (C [209,729,752,495,868,590,725]))))),
  (28266769651777, (D 994 (C [100,739,209,715,752,117,994]) (D 999 (C [100,739,209,715,752,999,483]) (C [739,209,715,752,117,364,1003])))),
  (30465792907329, (D 743 (D 994 (C [100,739,209,743,878,495,994]) (C [100,739,209,743,878,999,483])) (D 994 (C [100,739,209,715,752,495,994]) (C [100,739,209,715,752,999,483])))),
  (29329807611969, (D 718 (C [115,250,875,856,718,454,750]) (D 723 (C [115,250,875,723,207,454,750]) (C [88,727,750,115,250,875,856])))),
  (29400674572353, (D 1001 (D 732 (C [115,250,1001,863,732,454,750]) (C [115,250,1001,737,207,454,750])) (D 732 (C [115,1006,350,863,732,454,750]) (C [115,1006,350,737,207,454,750])))),
  (29469394049089, (D 997 (C [103,350,737,207,454,750,997]) (D 1001 (C [737,207,454,750,115,250,1001]) (C [350,737,207,454,750,115,1006])))),
  (30428279052353, (D 716 (C [74,335,743,1004,495,868,716]) (D 720 (C [743,1004,495,868,590,221,720]) (C [335,743,1004,495,868,590,725])))),
  (30465860016193, (D 578 (D 730 (D 994 (C [74,335,743,878,495,994,730]) (C [74,335,743,878,999,483,730])) (D 994 (C [335,743,878,495,994,100,739]) (C [335,743,878,999,483,100,739]))) (D 238 (C [743,878,495,238,163,319,587]) (D 730 (D 994 (C [74,335,743,248,495,994,730]) (C [74,335,743,248,999,483,730])) (D 994 (C [335,743,248,495,994,100,739]) (C [335,743,248,999,483,100,739])))))),
  (30534579492929, (D 994 (C [74,335,743,878,495,994,730]) (D 999 (C [74,335,743,878,999,483,730]) (C [74,335,743,1004,236,483,730])))),
  (24927329884225, (D 591 (C [114,879,223,470,591,628,497]) (D 596 (C [114,879,223,596,192,628,497]) (C [114,879,601,309,192,628,497])))),
  (24929477367873, (D 596 (D 870 (C [88,349,596,192,628,497,870]) (C [349,596,192,628,497,114,879])) (D 870 (C [88,601,309,192,628,497,870]) (C [601,309,192,628,497,114,879]))))
]

private theorem pass56 : block56.all approved = true := by decide +kernel

private def block57 : List (Nat × Cert) := [
  (27128500623425, (D 596 (D 619 (C [88,349,596,619,250,497,870]) (C [88,349,596,192,628,497,870])) (D 619 (C [88,601,309,619,250,497,870]) (C [88,601,309,192,628,497,870])))),
  (24931624851521, (D 870 (C [88,601,309,192,628,497,870]) (D 875 (C [88,601,309,192,628,875,471]) (C [601,309,192,628,497,114,879])))),
  (27130648107073, (D 619 (D 870 (C [88,601,309,619,250,497,870]) (C [88,601,309,619,250,875,471])) (D 870 (C [88,601,309,192,628,497,870]) (C [88,601,309,192,628,875,471])))),
  (29329671362625, (D 619 (C [88,601,309,619,250,875,471]) (D 624 (C [88,601,624,115,250,875,471]) (C [88,601,309,192,628,875,471])))),
  (26025768818753, (D 589 (D 468 (C [59,621,364,1003,872,468,589]) (D 85 (C [76,85,472,481,224,163,333]) (C [59,621,364,1003,872,90,589]))) (D 594 (C [59,621,364,1003,872,594,442]) (D 468 (C [621,364,1003,872,468,715,598]) (D 85 (C [76,85,472,481,224,163,333]) (C [621,364,1003,872,90,715,598])))))),
  (26027916302401, (D 238 (D 580 (C [59,621,238,163,333,580,442]) (D 589 (D 872 (C [59,621,238,1003,872,468,589]) (C [59,621,238,877,221,468,589])) (D 872 (C [59,621,238,1003,872,594,442]) (C [59,621,238,877,221,594,442])))) (D 589 (D 872 (C [59,621,364,247,872,468,589]) (C [59,621,364,877,221,468,589])) (D 872 (C [59,621,364,247,872,594,442]) (C [59,621,364,877,221,594,442]))))),
  (28226939557953, (D 589 (D 621 (C [59,621,364,877,221,468,589]) (C [117,364,877,221,468,589,626])) (D 621 (C [59,621,364,877,221,594,442]) (C [117,364,877,221,594,442,626])))),
  (26030063786049, (D 868 (C [59,621,868,716,221,594,442]) (D 872 (C [59,621,364,1003,872,594,442]) (C [59,621,364,877,221,594,442])))),
  (28229087041601, (D 338 (D 621 (D 868 (C [59,621,868,338,221,594,442]) (C [59,621,364,877,221,594,442])) (D 868 (C [117,868,338,221,594,442,626]) (C [117,364,877,221,594,442,626]))) (D 603 (D 621 (D 868 (C [59,621,868,716,221,594,442]) (C [59,621,364,877,221,594,442])) (D 868 (C [117,868,716,221,594,442,626]) (C [117,364,877,221,594,442,626]))) (C [59,607,224,163,347,594,442])))),
  (30428110297153, (D 617 (D 113 (D 495 (C [1004,495,868,716,221,594,617]) (C [76,113,500,481,224,163,333])) (C [117,868,716,221,594,617,1004])) (D 621 (C [59,621,868,716,221,594,442]) (D 113 (D 495 (C [626,495,868,716,221,594,442]) (C [76,113,500,481,224,163,333])) (C [117,868,716,221,594,442,626]))))),
  (27128569829441, (D 718 (D 71 (D 454 (C [71,745,250,497,870,718,454]) (C [62,71,458,481,224,163,319])) (C [76,575,745,250,497,870,718])) (D 722 (C [88,349,722,745,250,497,870]) (C [88,727,575,745,250,497,870])))),
  (27130717313089, (D 870 (D 718 (D 71 (D 454 (C [71,745,250,497,870,718,454]) (C [62,71,458,481,224,163,319])) (C [76,575,745,250,497,870,718])) (C [88,727,575,745,250,497,870])) (D 718 (D 71 (D 454 (C [71,745,250,875,471,718,454]) (C [62,71,458,481,224,163,319])) (C [76,575,745,250,875,471,718])) (C [88,727,575,745,250,875,471])))),
  (29329740568641, (D 745 (D 718 (D 454 (C [250,875,471,718,454,575,745]) (D 71 (C [62,71,458,481,224,163,319]) (C [76,575,745,250,875,471,718]))) (C [88,727,575,745,250,875,471])) (D 718 (D 454 (C [115,250,875,471,718,454,750]) (D 71 (C [62,71,458,481,224,163,319]) (C [76,750,115,250,875,471,718]))) (C [88,727,750,115,250,875,471])))),
  (27201584273473, (D 224 (D 875 (D 71 (D 366 (C [62,71,745,250,497,366,319]) (D 454 (D 996 (C [71,745,250,497,996,732,454]) (D 1001 (C [71,745,250,1001,863,732,454]) (C [62,71,745,1006,224,163,319]))) (C [62,71,458,467,210,163,319]))) (D 996 (C [76,575,745,250,497,996,732]) (D 1001 (C [76,575,745,250,1001,863,732]) (C [76,575,745,1006,224,863,732])))) (D 71 (C [62,71,745,880,210,163,319]) (D 996 (C [76,575,745,250,497,996,732]) (D 1001 (C [76,575,745,250,1001,863,732]) (C [76,575,745,1006,224,863,732]))))) (D 875 (D 71 (D 366 (C [62,71,745,250,497,366,319]) (D 454 (D 996 (C [71,745,250,497,996,732,454]) (D 1001 (C [71,745,250,1001,233,732,454]) (C [71,745,1006,350,233,732,454]))) (C [62,71,458,467,210,163,319]))) (D 996 (C [76,575,745,250,497,996,732]) (D 1001 (C [76,575,745,250,1001,233,732]) (C [76,575,745,1006,350,233,732])))) (D 71 (C [62,71,745,880,210,163,319]) (C [76,575,745,880,210,233,732]))))),
  (29400607529025, (D 1001 (D 224 (D 745 (D 454 (C [250,1001,863,732,454,575,745]) (D 71 (C [62,71,458,467,210,163,319]) (C [76,575,745,250,1001,863,732]))) (D 454 (C [115,250,1001,863,732,454,750]) (D 71 (C [62,71,458,467,210,163,319]) (C [76,750,115,250,1001,863,732])))) (D 745 (D 454 (C [250,1001,233,732,454,575,745]) (D 71 (C [62,71,458,467,210,163,319]) (C [76,575,458,467,210,233,732]))) (D 454 (C [115,250,1001,233,732,454,750]) (D 71 (C [62,71,458,467,210,163,319]) (C [76,575,458,467,210,233,732]))))) (D 224 (D 745 (D 71 (C [62,71,745,1006,224,163,319]) (C [76,575,745,1006,224,863,732])) (D 454 (C [115,1006,224,863,732,454,750]) (D 71 (C [62,71,458,467,210,163,319]) (C [76,750,115,1006,224,863,732])))) (D 745 (D 454 (C [1006,350,233,732,454,575,745]) (D 71 (C [62,71,458,467,210,163,319]) (C [76,575,458,467,210,233,732]))) (D 454 (C [115,1006,350,233,732,454,750]) (D 71 (C [62,71,458,467,210,163,319]) (C [76,575,458,467,210,233,732]))))))),
  (28227041269825, (D 715 (C [117,364,877,221,468,715,752]) (D 720 (C [117,364,877,221,720,456,752]) (C [117,364,877,725,209,456,752]))))
]

private theorem pass57 : block57.all approved = true := by decide +kernel

private def block58 : List (Nat × Cert) := [
  (28229188753473, (D 720 (D 868 (C [117,868,590,221,720,456,752]) (C [117,364,877,221,720,456,752])) (D 868 (C [117,868,590,725,209,456,752]) (C [117,364,877,725,209,456,752])))),
  (30428212009025, (D 720 (D 338 (D 743 (D 113 (D 495 (C [1004,495,868,338,221,720,743]) (C [62,113,500,481,224,163,319])) (C [117,868,338,221,720,743,1004])) (D 113 (D 495 (C [752,495,868,338,221,720,456]) (C [62,113,500,481,224,163,319])) (C [117,868,338,221,720,456,752]))) (D 743 (D 495 (C [720,743,1004,495,868,590,221]) (C [163,347,720,743,500,481,224])) (D 113 (D 495 (C [752,495,868,590,221,720,456]) (C [62,113,500,481,224,163,319])) (C [117,868,590,221,720,456,752])))) (D 338 (D 743 (D 113 (D 495 (C [62,113,1004,495,868,338,319]) (C [62,113,500,481,224,163,319])) (C [117,868,338,725,209,743,1004])) (D 113 (D 495 (C [62,113,752,495,868,338,319]) (C [62,113,500,481,224,163,319])) (C [117,868,338,725,209,456,752]))) (D 743 (D 113 (D 495 (C [1004,495,868,590,725,209,743]) (C [62,113,500,481,224,163,319])) (C [117,868,590,725,209,743,1004])) (D 113 (D 495 (C [752,495,868,590,725,209,456]) (C [62,113,500,481,224,163,319])) (C [117,868,590,725,209,456,752])))))),
  (28266769717313, (D 994 (C [100,739,209,456,752,117,994]) (D 999 (C [100,739,209,456,752,999,483]) (C [739,209,456,752,117,364,1003])))),
  (30465792972865, (D 743 (D 994 (D 113 (D 495 (C [878,495,994,100,739,209,743]) (C [62,113,500,467,210,163,319])) (C [100,739,209,743,878,117,994])) (C [100,739,209,743,878,999,483])) (D 994 (D 113 (D 495 (C [752,495,994,100,739,209,456]) (C [62,113,500,467,210,163,319])) (C [100,739,209,456,752,117,994])) (C [100,739,209,456,752,999,483])))),
  (29329807677505, (D 718 (C [115,250,875,471,718,454,750]) (D 723 (C [115,250,875,723,207,454,750]) (C [88,727,750,115,250,875,471])))),
  (29400674637889, (D 1001 (D 732 (C [115,250,1001,863,732,454,750]) (C [115,250,1001,737,207,454,750])) (D 732 (C [115,1006,350,863,732,454,750]) (C [115,1006,350,737,207,454,750])))),
  (29469394114625, (D 997 (C [103,350,737,207,454,750,997]) (D 1001 (C [737,207,454,750,115,250,1001]) (C [350,737,207,454,750,115,1006])))),
  (30428279117889, (D 338 (D 578 (D 113 (D 495 (C [62,113,1004,495,868,338,319]) (C [62,113,500,481,224,163,319])) (D 716 (C [74,335,743,1004,117,868,716]) (D 720 (C [743,1004,117,868,338,221,720]) (C [335,743,1004,117,868,338,725])))) (D 495 (C [743,1004,495,868,338,319,587]) (C [743,500,481,224,163,319,587]))) (D 578 (D 113 (D 495 (D 716 (C [1004,495,868,716,74,335,743]) (D 720 (C [1004,495,868,590,221,720,743]) (C [1004,495,868,590,725,335,743]))) (C [62,113,500,481,224,163,319])) (D 716 (C [74,335,743,1004,117,868,716]) (D 720 (C [743,1004,117,868,590,221,720]) (C [335,743,1004,117,868,590,725])))) (D 495 (D 716 (C [74,335,743,1004,495,868,716]) (D 720 (C [743,1004,495,868,590,221,720]) (C [335,743,1004,495,868,590,725]))) (C [743,500,481,224,163,319,587]))))),
  (30465860081729, (D 578 (D 730 (D 994 (D 113 (D 495 (C [878,495,994,730,74,335,743]) (C [62,113,500,467,210,163,319])) (C [74,335,743,878,117,994,730])) (C [74,335,743,878,999,483,730])) (D 994 (D 113 (D 495 (C [878,495,994,100,739,335,743]) (C [62,113,500,467,210,163,319])) (C [335,743,878,117,994,100,739])) (C [335,743,878,999,483,100,739]))) (D 495 (D 238 (C [743,878,495,238,163,319,587]) (D 730 (D 994 (C [74,335,743,248,495,994,730]) (C [74,335,743,248,999,483,730])) (D 994 (C [335,743,248,495,994,100,739]) (C [335,743,248,999,483,100,739])))) (C [743,500,467,210,163,319,587])))),
  (30534579558465, (D 994 (D 113 (D 495 (C [878,495,994,730,74,335,743]) (C [62,113,500,467,210,163,319])) (C [74,335,743,878,117,994,730])) (D 999 (C [74,335,743,878,999,483,730]) (C [74,335,743,1004,236,483,730])))),
  (24927261693057, (D 717 (C [114,879,223,596,717,754,371]) (D 722 (C [114,879,223,722,731,754,371]) (C [114,879,727,449,731,754,371])))),
  (24929409176705, (D 870 (D 722 (C [88,223,722,731,754,371,870]) (C [88,727,449,731,754,371,870])) (D 722 (C [223,722,731,754,371,114,879]) (C [727,449,731,754,371,114,879])))),
  (27128432432257, (D 340 (D 722 (D 745 (C [88,223,722,745,250,623,870]) (C [88,223,722,731,754,623,870])) (D 745 (C [88,727,449,745,250,623,870]) (C [88,727,449,731,754,623,870]))) (D 367 (C [367,250,623,870,88,223,344]) (D 1001 (C [311,607,1001,870,88,223,344]) (D 722 (D 745 (C [88,223,722,745,250,371,870]) (C [88,223,722,731,754,371,870])) (D 745 (C [88,727,449,745,250,371,870]) (C [88,727,449,731,754,371,870]))))))),
  (24931556660353, (D 870 (C [88,727,449,731,754,371,870]) (D 875 (C [88,727,449,731,754,875,597]) (C [727,449,731,754,371,114,879])))),
  (27130579915905, (D 870 (D 745 (C [88,727,449,745,250,623,870]) (C [88,727,449,731,754,623,870])) (D 745 (C [88,727,449,745,250,875,597]) (C [88,727,449,731,754,875,597])))),
  (29329603171457, (D 745 (C [88,727,449,745,250,875,597]) (D 750 (C [88,727,750,115,250,875,597]) (C [88,727,449,731,754,875,597]))))
]

private theorem pass58 : block58.all approved = true := by decide +kernel

private def block59 : List (Nat × Cert) := [
  (26025733133441, (D 715 (C [73,747,238,1003,872,342,715]) (D 720 (C [73,747,238,1003,872,720,582]) (C [747,238,1003,872,342,463,724])))),
  (26027880617089, (D 872 (D 715 (C [73,747,238,1003,872,342,715]) (C [73,747,238,1003,872,720,582])) (D 715 (C [73,747,238,877,858,342,715]) (C [73,747,238,877,858,720,582])))),
  (28226903872641, (D 211 (D 238 (D 715 (D 747 (C [73,747,238,877,858,342,715]) (C [117,238,877,858,342,715,752])) (D 747 (C [73,747,238,877,858,720,582]) (C [117,238,877,858,720,582,752]))) (C [117,490,877,858,342,211,248])) (D 238 (D 715 (D 747 (C [73,747,238,877,221,342,715]) (C [117,238,877,221,342,715,752])) (D 747 (C [73,747,238,877,221,720,582]) (C [117,238,877,221,720,582,752]))) (D 715 (D 747 (C [73,747,490,877,221,342,715]) (C [117,490,877,221,342,715,752])) (D 747 (C [73,747,490,877,221,720,582]) (C [117,490,877,221,720,582,752])))))),
  (26030028100737, (D 868 (C [73,747,868,464,221,720,582]) (D 872 (C [73,747,238,1003,872,720,582]) (C [73,747,238,877,221,720,582])))),
  (28229051356289, (D 325 (D 747 (D 868 (C [747,868,464,221,720,582,73]) (C [747,490,877,221,720,582,73])) (D 868 (C [117,868,464,221,720,582,752]) (C [117,490,877,221,720,582,752]))) (D 854 (C [311,607,854,464,221,720,330]) (D 747 (D 868 (C [73,747,868,464,221,720,330]) (C [73,747,490,877,221,720,330])) (D 868 (C [117,868,464,221,720,330,752]) (C [117,490,877,221,720,330,752])))))),
  (30428074611841, (D 743 (C [221,720,743,1004,369,868,464]) (D 747 (C [73,747,868,464,221,720,582]) (C [221,720,582,752,369,868,464])))),
  (27128566649985, (D 718 (C [250,623,870,718,328,449,745]) (D 722 (C [88,223,722,745,250,623,870]) (C [88,727,449,745,250,623,870])))),
  (27130714133633, (D 718 (D 870 (C [250,623,870,718,328,449,745]) (C [250,875,597,718,328,449,745])) (D 870 (C [88,727,449,745,250,623,870]) (C [88,727,449,745,250,875,597])))),
  (29329737389185, (D 718 (D 745 (C [250,875,597,718,328,449,745]) (C [115,250,875,597,718,328,750])) (D 745 (C [88,727,449,745,250,875,597]) (C [88,727,750,115,250,875,597])))),
  (27201581094017, (D 996 (C [732,328,449,745,250,623,996]) (D 1001 (C [863,732,328,449,745,250,1001]) (C [224,863,732,328,449,745,1006])))),
  (29400604349569, (D 607 (D 71 (D 580 (D 1001 (D 745 (C [863,732,328,71,745,250,1001]) (C [863,732,328,750,115,250,1001])) (D 745 (C [224,863,732,328,71,745,1006]) (C [224,863,732,328,750,115,1006]))) (C [607,224,863,732,328,71,584])) (C [29,311,607,224,863,732,76])) (D 1001 (D 745 (C [250,1001,611,732,328,449,745]) (C [115,250,1001,611,732,328,750])) (D 745 (C [1006,224,611,732,328,449,745]) (C [115,1006,224,611,732,328,750]))))),
  (28227038090369, (D 715 (C [117,490,877,858,342,715,752]) (D 720 (C [117,490,877,858,720,582,752]) (C [117,490,877,725,209,582,752])))),
  (28229185574017, (D 720 (D 868 (C [117,868,464,221,720,582,752]) (C [117,490,877,221,720,582,752])) (D 868 (C [117,868,464,725,209,582,752]) (C [117,490,877,725,209,582,752])))),
  (30428208829569, (D 621 (D 86 (D 720 (D 743 (C [868,86,221,720,743,1004,369]) (C [868,86,221,720,582,752,369])) (D 743 (C [868,86,725,209,743,1004,369]) (C [868,86,725,209,582,752,369]))) (C [29,311,621,868,464,221,90])) (D 720 (D 743 (C [743,626,369,868,464,221,720]) (C [582,752,369,868,464,221,720])) (D 743 (C [209,743,626,369,868,464,725]) (C [209,582,752,369,868,464,725]))))),
  (28266766537857, (D 994 (C [100,739,209,582,752,117,994]) (D 999 (C [100,739,209,582,752,999,357]) (C [739,209,582,752,117,490,1003])))),
  (30465789793409, (D 478 (D 451 (D 743 (D 994 (C [100,739,209,743,878,369,994]) (C [100,739,209,743,878,999,357])) (D 994 (C [100,739,209,582,752,369,994]) (C [100,739,209,582,752,999,357]))) (D 743 (D 994 (C [100,739,209,743,878,369,994]) (C [100,739,209,743,878,999,357])) (D 994 (C [100,739,209,582,752,369,994]) (C [100,739,209,582,752,999,357])))) (D 451 (C [100,739,209,582,451,488,357]) (D 743 (D 994 (C [100,739,209,743,878,369,994]) (C [100,739,209,743,878,999,357])) (D 994 (C [100,739,209,582,752,369,994]) (C [100,739,209,582,752,999,357]))))))
]

private theorem pass59 : block59.all approved = true := by decide +kernel

private def block60 : List (Nat × Cert) := [
  (29329804498049, (D 718 (C [115,250,875,597,718,328,750]) (D 723 (C [115,250,875,723,732,328,750]) (C [88,727,750,115,250,875,597])))),
  (29400671458433, (D 732 (D 1001 (C [115,250,1001,863,732,328,750]) (C [115,1006,224,863,732,328,750])) (D 1001 (C [115,250,1001,737,718,328,750]) (C [115,1006,224,737,718,328,750])))),
  (29469390935169, (D 997 (C [103,476,737,718,328,750,997]) (D 1001 (C [737,718,328,750,115,250,1001]) (C [476,737,718,328,750,115,1006])))),
  (30428275938433, (D 716 (C [74,209,743,1004,369,868,716]) (D 720 (C [743,1004,369,868,464,221,720]) (C [209,743,1004,369,868,464,725])))),
  (30465856902273, (D 730 (D 994 (C [74,209,743,878,369,994,730]) (C [74,209,743,878,999,357,730])) (D 994 (C [209,743,878,369,994,100,739]) (C [209,743,878,999,357,100,739])))),
  (30534576379009, (D 994 (C [74,209,743,878,369,994,730]) (D 999 (C [74,209,743,878,999,609,730]) (C [74,209,743,1004,236,609,730])))),
  (24927329883265, (D 591 (C [114,879,223,470,591,628,371]) (D 596 (C [114,879,223,596,605,628,371]) (C [114,879,601,582,605,628,371])))),
  (24929477366913, (D 870 (D 596 (C [88,223,596,605,628,371,870]) (C [88,601,582,605,628,371,870])) (D 596 (C [223,596,605,628,371,114,879]) (C [601,582,605,628,371,114,879])))),
  (27128500622465, (D 340 (D 367 (D 718 (C [29,367,250,497,870,718,76]) (D 596 (D 619 (C [250,497,870,88,223,596,619]) (C [497,870,88,223,596,605,628])) (D 619 (C [250,497,870,88,601,582,619]) (C [497,870,88,601,582,605,628])))) (D 596 (D 619 (C [88,223,596,619,250,371,870]) (C [88,223,596,605,628,371,870])) (D 619 (C [88,601,582,619,250,371,870]) (C [88,601,582,605,628,371,870])))) (D 367 (C [367,250,497,870,88,223,344]) (D 1001 (C [297,481,1001,870,88,223,344]) (D 596 (D 619 (C [88,223,596,619,250,371,870]) (C [88,223,596,605,628,371,870])) (D 619 (C [88,601,582,619,250,371,870]) (C [88,601,582,605,628,371,870]))))))),
  (24931624850561, (D 870 (C [88,601,582,605,628,371,870]) (D 875 (C [88,601,582,605,628,875,471]) (C [601,582,605,628,371,114,879])))),
  (27130648106113, (D 870 (D 619 (C [88,601,582,619,250,497,870]) (C [88,601,582,605,628,497,870])) (D 619 (C [88,601,582,619,250,875,471]) (C [88,601,582,605,628,875,471])))),
  (29329671361665, (D 619 (C [88,601,582,619,250,875,471]) (D 624 (C [88,601,624,115,250,875,471]) (C [88,601,582,605,628,875,471])))),
  (26025768817793, (D 589 (C [59,621,238,1003,872,342,589]) (D 594 (C [59,621,238,1003,872,594,442]) (C [621,238,1003,872,342,715,598])))),
  (26027916301441, (D 311 (D 742 (D 589 (D 872 (C [621,238,1003,872,342,589,59]) (C [621,238,877,858,342,589,59])) (D 872 (C [621,238,1003,872,594,442,59]) (C [621,238,877,858,594,442,59]))) (C [29,311,621,238,1003,746,76])) (D 589 (D 872 (C [59,621,238,1003,872,342,589]) (C [59,621,238,877,858,342,589])) (D 872 (C [59,621,238,1003,872,594,316]) (C [59,621,238,877,858,594,316]))))),
  (28226939556993, (D 211 (D 238 (D 589 (D 621 (C [59,621,238,877,858,342,589]) (C [117,238,877,858,342,589,626])) (D 621 (C [59,621,238,877,858,594,442]) (C [117,238,877,858,594,442,626]))) (C [117,742,877,858,342,211,248])) (D 238 (D 589 (D 621 (C [59,621,238,877,221,342,589]) (C [117,238,877,221,342,589,626])) (D 621 (C [59,621,238,877,221,594,442]) (C [117,238,877,221,594,442,626]))) (D 589 (D 621 (C [59,621,742,877,221,342,589]) (C [117,742,877,221,342,589,626])) (D 621 (C [59,621,742,877,221,594,442]) (C [117,742,877,221,594,442,626])))))),
  (26030063785089, (D 868 (C [59,621,868,716,221,594,442]) (D 872 (C [59,621,238,1003,872,594,442]) (C [59,621,238,877,221,594,442]))))
]

private theorem pass60 : block60.all approved = true := by decide +kernel

private def block61 : List (Nat × Cert) := [
  (28229087040641, (D 311 (D 621 (D 868 (C [621,868,716,221,594,442,59]) (C [621,742,877,221,594,442,59])) (D 868 (C [117,868,716,221,594,442,626]) (C [117,742,877,221,594,442,626]))) (D 854 (C [297,481,854,716,221,594,316]) (D 621 (D 868 (C [59,621,868,716,221,594,316]) (C [59,621,742,877,221,594,316])) (D 868 (C [117,868,716,221,594,316,626]) (C [117,742,877,221,594,316,626])))))),
  (30428110296193, (D 617 (C [221,594,617,1004,369,868,716]) (D 621 (C [59,621,868,716,221,594,442]) (C [221,594,442,626,369,868,716])))),
  (27128569828481, (D 718 (C [250,497,870,718,328,575,745]) (D 722 (C [88,223,722,745,250,497,870]) (C [88,727,575,745,250,497,870])))),
  (27130717312129, (D 718 (D 870 (C [250,497,870,718,328,575,745]) (C [250,875,471,718,328,575,745])) (D 870 (C [88,727,575,745,250,497,870]) (C [88,727,575,745,250,875,471])))),
  (29329740567681, (D 718 (D 745 (C [250,875,471,718,328,575,745]) (C [115,250,875,471,718,328,750])) (D 745 (C [88,727,575,745,250,875,471]) (C [88,727,750,115,250,875,471])))),
  (27201584272513, (D 996 (C [732,328,575,745,250,497,996]) (D 1001 (C [863,732,328,575,745,250,1001]) (C [224,863,732,328,575,745,1006])))),
  (29400607528065, (D 71 (D 745 (D 1001 (C [71,745,250,1001,863,732,328]) (C [71,745,1006,224,863,732,328])) (D 1001 (C [115,250,1001,863,732,328,750]) (C [115,1006,224,863,732,328,750]))) (D 481 (C [29,297,481,224,863,732,76]) (D 745 (D 1001 (C [76,575,745,250,1001,485,732]) (C [76,575,745,1006,224,485,732])) (D 1001 (C [76,750,115,250,1001,485,732]) (C [76,750,115,1006,224,485,732])))))),
  (28227041268865, (D 715 (C [117,616,877,858,342,715,752]) (D 720 (C [117,616,877,858,720,456,752]) (C [117,616,877,725,209,456,752])))),
  (28229188752513, (D 720 (D 868 (C [117,868,590,221,720,456,752]) (C [117,616,877,221,720,456,752])) (D 868 (C [117,868,590,725,209,456,752]) (C [117,616,877,725,209,456,752])))),
  (30428212008065, (D 495 (D 86 (D 720 (D 743 (C [868,86,221,720,743,1004,369]) (C [868,86,221,720,456,752,369])) (D 743 (C [868,86,725,209,743,1004,369]) (C [868,86,725,209,456,752,369]))) (C [29,297,495,868,590,221,90])) (D 720 (D 743 (C [743,500,369,868,590,221,720]) (C [456,752,369,868,590,221,720])) (D 743 (C [209,743,500,369,868,590,725]) (C [209,456,752,369,868,590,725]))))),
  (28266769716353, (D 994 (C [100,739,209,456,752,117,994]) (D 999 (C [100,739,209,456,752,999,357]) (C [739,209,456,752,117,616,1003])))),
  (30465792971905, (D 994 (D 743 (C [100,739,209,743,878,369,994]) (C [100,739,209,456,752,369,994])) (D 743 (C [100,739,209,743,878,999,357]) (C [100,739,209,456,752,999,357])))),
  (29329807676545, (D 718 (C [115,250,875,471,718,328,750]) (D 723 (C [115,250,875,723,732,328,750]) (C [88,727,750,115,250,875,471])))),
  (29400674636929, (D 732 (D 1001 (C [115,250,1001,863,732,328,750]) (C [115,1006,224,863,732,328,750])) (D 1001 (C [115,250,1001,737,718,328,750]) (C [115,1006,224,737,718,328,750])))),
  (29469394113665, (D 997 (C [103,602,737,718,328,750,997]) (D 1001 (C [737,718,328,750,115,250,1001]) (C [602,737,718,328,750,115,1006])))),
  (30428279116929, (D 716 (C [74,209,743,1004,369,868,716]) (D 720 (C [743,1004,369,868,590,221,720]) (C [209,743,1004,369,868,590,725]))))
]

private theorem pass61 : block61.all approved = true := by decide +kernel

private def block62 : List (Nat × Cert) := [
  (30465860080769, (D 730 (D 994 (C [74,209,743,878,369,994,730]) (C [74,209,743,878,999,357,730])) (D 994 (C [209,743,878,369,994,100,739]) (C [209,743,878,999,357,100,739])))),
  (30534579557505, (D 994 (C [74,209,743,878,369,994,730]) (D 999 (C [74,209,743,878,999,483,730]) (C [74,209,743,1004,236,483,730])))),
  (24927329884321, (D 591 (C [114,879,349,470,591,628,245]) (D 596 (C [114,879,349,596,605,628,245]) (C [114,879,601,309,605,628,245])))),
  (24929477367969, (D 870 (D 596 (C [88,349,596,605,628,245,870]) (C [88,601,309,605,628,245,870])) (D 596 (C [349,596,605,628,245,114,879]) (C [601,309,605,628,245,114,879])))),
  (27128500623521, (D 596 (D 619 (D 366 (D 1001 (C [15,171,481,1001,366,333,76]) (C [88,349,596,619,1006,497,870])) (C [88,349,596,619,376,497,870])) (C [88,349,596,605,628,497,870])) (D 619 (D 366 (D 1001 (C [15,171,481,1001,366,333,76]) (C [88,601,309,619,1006,497,870])) (C [88,601,309,619,376,497,870])) (C [88,601,309,605,628,497,870])))),
  (24931624851617, (D 870 (C [88,601,309,605,628,245,870]) (D 875 (C [88,601,309,605,628,875,471]) (C [601,309,605,628,245,114,879])))),
  (27130648107169, (D 870 (D 619 (D 366 (D 1001 (C [15,171,481,1001,366,333,76]) (C [88,601,309,619,1006,497,870])) (C [88,601,309,619,376,497,870])) (C [88,601,309,605,628,497,870])) (D 619 (D 366 (D 1001 (C [15,171,481,1001,366,333,76]) (C [88,601,309,619,1006,875,471])) (C [88,601,309,619,376,875,471])) (C [88,601,309,605,628,875,471])))),
  (29329671362721, (D 619 (C [88,601,309,619,376,875,471]) (D 624 (C [88,601,624,115,376,875,471]) (C [88,601,309,605,628,875,471])))),
  (26025768818849, (D 589 (C [59,621,364,1003,872,216,589]) (D 594 (C [59,621,364,1003,872,594,442]) (C [621,364,1003,872,216,715,598])))),
  (26027916302497, (D 185 (D 742 (D 589 (D 872 (C [621,364,1003,872,216,589,59]) (C [621,364,877,858,216,589,59])) (D 872 (C [621,364,1003,872,594,442,59]) (C [621,364,877,858,594,442,59]))) (C [15,185,621,364,1003,746,76])) (D 589 (D 872 (C [59,621,364,1003,872,216,589]) (C [59,621,364,877,858,216,589])) (D 872 (C [59,621,364,1003,872,594,190]) (C [59,621,364,877,858,594,190]))))),
  (28226939558049, (D 621 (D 589 (C [59,621,364,877,858,216,589]) (C [59,621,364,877,858,594,442])) (D 589 (C [117,364,877,858,216,589,626]) (C [117,364,877,858,594,442,626])))),
  (26030063786145, (D 868 (D 854 (D 338 (C [15,171,481,854,338,333,76]) (C [716,347,594,442,59,621,868])) (C [59,621,868,716,858,594,442])) (D 872 (C [59,621,364,1003,872,594,442]) (D 854 (D 338 (C [15,171,481,854,338,333,76]) (C [347,594,442,59,621,364,877])) (C [59,621,364,877,858,594,442]))))),
  (28229087041697, (D 621 (D 185 (D 868 (D 338 (C [15,185,621,868,338,333,76]) (C [621,868,716,347,594,442,59])) (D 854 (D 338 (C [15,171,481,854,338,333,76]) (C [347,594,442,59,621,364,877])) (C [621,364,877,858,594,442,59]))) (D 868 (D 854 (D 338 (C [15,171,481,854,338,333,76]) (C [716,347,594,190,59,621,868])) (C [59,621,868,716,858,594,190])) (D 854 (D 338 (C [15,171,481,854,338,333,76]) (C [347,594,190,59,621,364,877])) (C [59,621,364,877,858,594,190])))) (D 185 (D 868 (D 854 (D 338 (C [15,171,481,854,338,333,76]) (C [716,347,594,442,626,117,868])) (C [117,868,716,858,594,442,626])) (D 854 (D 338 (C [15,171,481,854,338,333,76]) (C [347,594,442,626,117,364,877])) (C [117,364,877,858,594,442,626]))) (D 868 (D 854 (D 338 (C [15,171,481,854,338,333,76]) (C [171,481,854,716,347,594,190])) (C [117,868,716,858,594,190,626])) (D 854 (D 338 (C [15,171,481,854,338,333,76]) (C [171,481,854,716,347,594,190])) (C [117,364,877,858,594,190,626])))))),
  (30428110297249, (D 185 (D 495 (D 338 (C [15,171,495,868,338,333,76]) (D 617 (C [868,716,347,594,617,1004,243]) (D 621 (C [868,716,347,594,442,59,621]) (C [868,716,347,594,442,626,243])))) (D 113 (D 338 (C [76,113,500,243,868,338,333]) (D 617 (C [500,243,868,716,347,594,617]) (D 621 (C [621,868,716,347,594,442,59]) (C [243,868,716,347,594,442,626])))) (D 338 (D 854 (C [15,171,481,854,338,333,76]) (D 617 (C [117,868,338,858,594,617,500]) (D 621 (C [15,185,621,868,338,333,76]) (C [117,868,338,858,594,442,626])))) (D 617 (C [117,868,716,347,594,617,500]) (D 621 (C [621,868,716,347,594,442,59]) (C [117,868,716,347,594,442,626])))))) (D 495 (D 338 (C [15,171,495,868,338,333,76]) (C [171,495,868,716,347,594,190])) (D 113 (D 338 (C [76,113,500,243,868,338,333]) (D 617 (C [500,243,868,716,347,594,617]) (D 621 (C [59,621,868,716,347,594,190]) (C [243,868,716,347,594,190,626])))) (D 338 (D 854 (C [15,171,481,854,338,333,76]) (D 617 (C [117,868,338,858,594,617,500]) (D 621 (C [59,621,868,338,858,594,190]) (C [117,868,338,858,594,190,626])))) (D 617 (C [117,868,716,347,594,617,500]) (D 621 (C [59,621,868,716,347,594,190]) (C [117,868,716,347,594,190,626])))))))),
  (27128569829537, (D 71 (D 592 (D 1001 (C [15,171,481,1001,870,592,62]) (C [62,71,745,1006,497,870,592])) (D 214 (D 366 (D 1001 (C [15,171,481,1001,366,319,62]) (C [62,71,745,1006,497,366,319])) (D 718 (C [71,745,376,497,870,718,202]) (D 722 (C [745,376,497,870,88,349,722]) (C [71,745,376,497,870,88,727])))) (D 1001 (C [171,481,1001,870,88,349,218]) (D 718 (C [71,745,1006,497,870,718,202]) (D 722 (C [745,1006,497,870,88,349,722]) (C [71,745,1006,497,870,88,727])))))) (D 592 (D 1001 (C [15,171,481,1001,870,592,62]) (D 718 (C [76,575,745,1006,497,870,718]) (D 722 (C [745,1006,497,870,88,349,722]) (C [575,745,1006,497,870,88,727])))) (D 214 (D 366 (D 1001 (C [15,171,481,1001,366,319,62]) (D 718 (C [76,575,745,1006,497,870,718]) (D 722 (C [745,1006,497,366,319,601,722]) (C [575,745,1006,497,870,88,727])))) (D 718 (C [76,575,745,376,497,870,718]) (D 722 (C [745,376,497,870,88,349,722]) (C [575,745,376,497,870,88,727])))) (D 1001 (C [171,481,1001,870,88,349,218]) (D 718 (C [76,575,745,1006,497,870,718]) (D 722 (C [745,1006,497,870,88,349,722]) (C [575,745,1006,497,870,88,727])))))))),
  (27130717313185, (D 718 (D 71 (D 870 (D 366 (D 1001 (C [15,171,481,1001,366,319,62]) (C [62,71,745,1006,497,366,319])) (C [71,745,376,497,870,718,202])) (D 366 (D 1001 (C [15,171,481,1001,366,319,62]) (C [62,71,745,1006,497,366,319])) (C [71,745,376,875,471,718,202]))) (D 870 (D 1001 (C [15,171,481,1001,870,718,76]) (C [76,575,745,1006,497,870,718])) (D 366 (D 1001 (C [15,171,481,1001,366,319,62]) (C [76,575,745,1006,875,471,718])) (C [76,575,745,376,875,471,718])))) (D 71 (D 870 (D 366 (D 1001 (C [15,171,481,1001,366,319,62]) (C [62,71,745,1006,497,366,319])) (C [71,745,376,497,870,88,727])) (D 366 (D 1001 (C [15,171,481,1001,366,319,62]) (C [62,71,745,1006,497,366,319])) (C [71,745,376,875,471,88,727]))) (D 870 (D 366 (D 1001 (C [15,171,481,1001,366,319,62]) (C [575,745,1006,497,870,88,727])) (C [575,745,376,497,870,88,727])) (D 366 (D 1001 (C [15,171,481,1001,366,319,62]) (C [575,745,1006,875,471,88,727])) (C [575,745,376,875,471,88,727]))))))
]

private theorem pass62 : block62.all approved = true := by decide +kernel

private def block63 : List (Nat × Cert) := [
  (29329740568737, (D 718 (D 745 (C [376,875,471,718,202,575,745]) (C [115,376,875,471,718,202,750])) (D 745 (C [88,727,575,745,376,875,471]) (C [88,727,750,115,376,875,471])))),
  (27201584273569, (D 996 (D 366 (D 875 (C [15,171,467,875,366,319,62]) (C [202,575,745,880,497,996,732])) (C [202,575,745,376,497,996,732])) (D 1001 (D 366 (D 875 (C [15,171,467,875,366,319,62]) (C [202,575,745,880,1001,863,732])) (C [202,575,745,376,1001,863,732])) (C [202,575,745,1006,350,863,732])))),
  (29400607529121, (D 71 (D 745 (D 1001 (C [71,745,376,1001,863,732,202]) (C [71,745,1006,350,863,732,202])) (D 1001 (C [115,376,1001,863,732,202,750]) (C [115,1006,350,863,732,202,750]))) (D 481 (C [15,171,481,350,863,732,76]) (D 745 (D 1001 (C [76,575,745,376,1001,485,732]) (C [76,575,745,1006,350,485,732])) (D 1001 (C [76,750,115,376,1001,485,732]) (C [76,750,115,1006,350,485,732])))))),
  (28227041269921, (D 715 (C [117,364,877,858,216,715,752]) (D 720 (C [117,364,877,858,720,456,752]) (C [117,364,877,725,335,456,752])))),
  (28229188753569, (D 868 (D 720 (D 854 (D 338 (C [15,171,481,854,338,319,62]) (C [590,347,720,456,752,117,868])) (C [117,868,590,858,720,456,752])) (C [117,868,590,725,335,456,752])) (D 720 (D 854 (D 338 (C [15,171,481,854,338,319,62]) (C [347,720,456,752,117,364,877])) (C [117,364,877,858,720,456,752])) (C [117,364,877,725,335,456,752])))),
  (30428212009121, (D 495 (D 338 (C [15,171,495,868,338,319,62]) (D 86 (D 743 (D 720 (C [868,86,347,720,743,1004,243]) (C [868,86,725,335,743,1004,243])) (D 720 (C [868,86,347,720,456,752,243]) (C [868,86,725,335,456,752,243]))) (C [15,171,495,868,590,347,90]))) (D 743 (D 720 (D 338 (D 854 (C [15,171,481,854,338,319,62]) (C [243,868,338,858,720,743,500])) (C [243,868,590,347,720,743,500])) (C [243,868,590,725,335,743,500])) (D 720 (D 338 (D 854 (C [15,171,481,854,338,319,62]) (C [243,868,338,858,720,456,752])) (C [243,868,590,347,720,456,752])) (C [243,868,590,725,335,456,752]))))),
  (28266769717409, (D 994 (C [100,739,335,456,752,117,994]) (D 999 (C [100,739,335,456,752,999,231]) (C [739,335,456,752,117,364,1003])))),
  (30465792972961, (D 994 (D 743 (C [100,739,335,743,878,243,994]) (C [100,739,335,456,752,243,994])) (D 743 (C [100,739,335,743,878,999,231]) (C [100,739,335,456,752,999,231])))),
  (29329807677601, (D 718 (C [115,376,875,471,718,202,750]) (D 723 (C [115,376,875,723,732,202,750]) (C [88,727,750,115,376,875,471])))),
  (29400674637985, (D 732 (D 1001 (C [115,376,1001,863,732,202,750]) (C [115,1006,350,863,732,202,750])) (D 1001 (C [115,376,1001,737,718,202,750]) (C [115,1006,350,737,718,202,750])))),
  (29469394114721, (D 997 (C [103,350,737,718,202,750,997]) (D 1001 (C [737,718,202,750,115,376,1001]) (C [350,737,718,202,750,115,1006])))),
  (30428279117985, (D 716 (C [74,335,743,1004,243,868,716]) (D 720 (D 338 (D 854 (C [15,171,481,854,338,319,62]) (C [743,1004,243,868,338,858,720])) (C [743,1004,243,868,590,347,720])) (C [335,743,1004,243,868,590,725])))),
  (30465860081825, (D 730 (D 994 (C [74,335,743,878,243,994,730]) (C [74,335,743,878,999,231,730])) (D 994 (C [335,743,878,243,994,100,739]) (C [335,743,878,999,231,100,739])))),
  (30534579558561, (D 994 (C [74,335,743,878,243,994,730]) (D 999 (C [74,335,743,878,999,483,730]) (D 352 (D 861 (C [15,171,467,861,352,319,62]) (C [74,335,743,1004,866,483,730])) (C [74,335,743,1004,362,483,730]))))),
  (24719023904866, (D 605 (C [628,497,744,1005,111,862,605]) (D 610 (C [66,628,497,744,1005,111,610]) (C [66,628,497,744,1005,615,309])))),
  (24787743381602, (D 591 (D 610 (D 996 (C [66,628,497,996,228,363,610]) (C [66,628,497,744,1005,363,610])) (D 996 (C [66,628,497,996,228,615,309]) (C [66,628,497,744,1005,615,309]))) (D 240 (D 875 (D 610 (D 996 (C [66,628,497,996,228,363,610]) (C [66,628,497,240,1005,363,610])) (D 996 (C [66,628,497,996,228,615,309]) (C [66,628,497,240,1005,615,309]))) (C [66,628,497,240,879,601,309])) (C [66,628,245,170,466,601,309]))))
]

private theorem pass63 : block63.all approved = true := by decide +kernel

private def block64 : List (Nat × Cert) := [
  (26986766637154, (D 619 (D 610 (C [124,497,996,228,363,610,619]) (C [124,497,996,228,615,309,619])) (D 610 (C [66,628,497,996,228,363,610]) (C [66,628,497,996,228,615,309])))),
  (24856462858338, (D 996 (C [66,628,497,996,228,615,309]) (D 1001 (C [66,628,1001,863,228,615,309]) (C [66,628,497,744,1005,615,309])))),
  (27055486113890, (D 619 (D 996 (C [124,497,996,228,615,309,619]) (C [124,1001,863,228,615,309,619])) (D 996 (C [66,628,497,996,228,615,309]) (C [66,628,1001,863,228,615,309])))),
  (29254509369442, (D 619 (C [124,1001,863,228,615,309,619]) (D 624 (C [124,1001,863,228,615,624,745]) (C [66,628,1001,863,228,615,309])))),
  (24927329818722, (D 591 (C [628,497,744,879,97,855,591]) (D 596 (C [66,628,497,744,879,97,596]) (C [66,628,497,744,879,601,309])))),
  (24929477302370, (D 596 (D 870 (C [66,628,497,870,214,349,596]) (C [66,628,497,744,879,349,596])) (D 870 (C [66,628,497,870,214,601,309]) (C [66,628,497,744,879,601,309])))),
  (27128500557922, (D 596 (D 619 (C [124,497,870,214,349,596,619]) (C [66,628,497,870,214,349,596])) (D 619 (C [124,497,870,214,601,309,619]) (C [66,628,497,870,214,601,309])))),
  (24931624786018, (D 870 (C [66,628,497,870,214,601,309]) (D 875 (C [66,628,875,856,214,601,309]) (C [66,628,497,744,879,601,309])))),
  (27130648041570, (D 619 (D 870 (C [124,497,870,214,601,309,619]) (C [124,875,856,214,601,309,619])) (D 870 (C [66,628,497,870,214,601,309]) (C [66,628,875,856,214,601,309])))),
  (29329671297122, (D 619 (C [124,875,856,214,601,309,619]) (D 624 (C [124,875,856,214,601,624,745]) (C [66,628,875,856,214,601,309])))),
  (24893003634786, (D 591 (C [628,497,996,879,97,722,591]) (D 596 (C [66,628,497,996,879,97,596]) (C [66,628,497,996,879,601,309])))),
  (24895151118434, (D 240 (D 596 (D 870 (C [66,628,497,870,214,349,596]) (C [66,628,497,240,879,349,596])) (D 870 (C [66,628,497,870,214,601,309]) (C [66,628,497,240,879,601,309]))) (D 577 (D 596 (D 870 (C [66,628,245,870,214,349,596]) (C [66,628,245,996,879,349,596])) (D 870 (C [66,628,245,870,214,601,309]) (C [66,628,245,996,879,601,309]))) (C [66,628,245,170,452,587,309])))),
  (27094174373986, (D 596 (D 619 (C [124,497,870,214,349,596,619]) (C [66,628,497,870,214,349,596])) (D 619 (C [124,497,870,214,601,309,619]) (C [66,628,497,870,214,601,309])))),
  (24897298602082, (D 870 (C [66,628,497,870,214,601,309]) (D 875 (C [66,628,875,723,214,601,309]) (C [66,628,497,996,879,601,309])))),
  (27096321857634, (D 466 (D 610 (D 619 (D 870 (C [124,497,870,214,601,309,619]) (C [124,875,723,214,601,309,619])) (D 870 (C [66,628,497,870,214,601,309]) (C [66,628,875,723,214,601,309]))) (C [66,614,231,170,466,601,309])) (D 619 (D 870 (C [124,497,870,214,601,309,619]) (C [124,875,471,214,601,309,619])) (D 870 (C [66,628,497,870,214,601,309]) (C [66,628,875,471,214,601,309]))))),
  (29295345113186, (D 619 (C [124,875,723,214,601,309,619]) (D 624 (C [124,875,723,214,601,624,997]) (C [66,628,875,723,214,601,309]))))
]

private theorem pass64 : block64.all approved = true := by decide +kernel

private def block65 : List (Nat × Cert) := [
  (24932799191138, (D 577 (C [628,497,870,753,83,729,577]) (D 582 (C [66,628,497,870,753,83,582]) (C [66,628,497,870,753,587,309])))),
  (24932866300002, (D 582 (D 744 (C [66,628,497,744,200,335,582]) (C [66,628,497,870,753,335,582])) (D 744 (C [66,628,497,744,200,587,309]) (C [66,628,497,870,753,587,309])))),
  (27131889555554, (D 582 (D 619 (C [124,497,744,200,335,582,619]) (C [66,628,497,744,200,335,582])) (D 619 (C [124,497,744,200,587,309,619]) (C [66,628,497,744,200,587,309])))),
  (24932933408866, (D 744 (C [66,628,497,744,200,587,309]) (D 749 (C [66,628,749,730,200,587,309]) (C [66,628,497,870,753,587,309])))),
  (27131956664418, (D 596 (D 619 (D 744 (C [124,497,744,200,587,309,619]) (C [124,749,730,200,587,309,619])) (D 744 (C [66,628,497,744,200,587,309]) (C [66,628,749,730,200,587,309]))) (D 452 (C [66,600,217,170,452,587,309]) (D 721 (C [66,600,721,457,200,587,309]) (D 619 (D 744 (C [124,497,744,200,587,309,619]) (C [124,749,457,200,587,309,619])) (D 744 (C [66,628,497,744,200,587,309]) (C [66,628,749,457,200,587,309]))))))),
  (29330979919970, (D 619 (C [124,749,730,200,587,309,619]) (D 624 (C [124,749,730,200,587,624,871]) (C [66,628,749,730,200,587,309])))),
  (25784176842850, (D 603 (C [185,621,364,877,998,230,603]) (D 608 (C [185,621,364,877,998,608,442]) (C [621,364,877,998,230,729,612])))),
  (25852896319586, (D 580 (D 112 (C [37,333,580,442,185,621,112]) (D 742 (D 603 (D 998 (C [185,621,364,121,998,482,603]) (C [185,621,364,1003,109,482,603])) (D 998 (C [442,185,621,364,121,998,608]) (C [442,185,621,364,1003,109,608]))) (C [580,442,185,621,364,121,746]))) (D 603 (D 998 (C [482,603,185,621,364,877,998]) (C [109,482,603,185,621,364,1003])) (D 998 (C [608,442,185,621,364,877,998]) (C [109,608,442,185,621,364,1003]))))),
  (28051919575138, (D 621 (D 603 (C [109,482,603,185,621,364,1003]) (C [109,608,442,185,621,364,1003])) (D 603 (C [109,482,603,626,243,364,1003]) (C [109,608,442,626,243,364,1003])))),
  (25921615796322, (D 994 (C [109,608,442,185,621,994,730]) (D 998 (C [608,442,185,621,364,877,998]) (C [109,608,442,185,621,364,1003])))),
  (28120639051874, (D 621 (D 994 (C [109,608,442,185,621,994,730]) (C [109,608,442,185,621,364,1003])) (D 994 (C [109,608,442,626,243,994,730]) (C [109,608,442,626,243,364,1003])))),
  (30319662307426, (D 617 (C [109,608,617,878,243,994,730]) (D 621 (C [109,608,442,185,621,994,730]) (C [109,608,442,626,243,994,730])))),
  (26025768753250, (D 589 (C [185,621,364,1003,872,216,589]) (D 594 (C [185,621,364,1003,872,594,442]) (C [621,364,1003,872,216,715,598])))),
  (26027916236898, (D 112 (D 580 (C [37,333,580,442,185,621,112]) (D 589 (D 872 (C [468,589,185,621,112,1003,872]) (C [95,468,589,185,621,112,877])) (D 872 (C [594,442,185,621,112,1003,872]) (C [95,594,442,185,621,112,877])))) (D 589 (D 872 (C [468,589,185,621,364,121,872]) (C [95,468,589,185,621,364,877])) (D 872 (C [594,442,185,621,364,121,872]) (C [95,594,442,185,621,364,877]))))),
  (28226939492450, (D 589 (D 621 (C [95,468,589,185,621,364,877]) (C [95,468,589,626,243,364,877])) (D 621 (C [95,594,442,185,621,364,877]) (C [95,594,442,626,243,364,877])))),
  (26030063720546, (D 868 (C [95,594,442,185,621,868,716]) (D 872 (C [594,442,185,621,364,1003,872]) (C [95,594,442,185,621,364,877]))))
]

private theorem pass65 : block65.all approved = true := by decide +kernel

private def block66 : List (Nat × Cert) := [
  (28229086976098, (D 338 (D 621 (D 868 (C [95,594,442,185,621,868,338]) (C [95,594,442,185,621,364,877])) (D 868 (C [95,594,442,626,243,868,338]) (C [95,594,442,626,243,364,877]))) (D 603 (D 621 (D 868 (C [594,442,185,621,868,716,95]) (C [594,442,185,621,364,877,95])) (D 868 (C [594,442,626,243,868,716,95]) (C [594,442,626,243,364,877,95]))) (C [37,347,594,442,185,607,98])))),
  (30428110231650, (D 617 (C [95,594,617,1004,243,868,716]) (D 621 (C [95,594,442,185,621,868,716]) (C [95,594,442,626,243,868,716])))),
  (25991442569314, (D 589 (C [185,621,364,751,872,216,589]) (D 594 (C [185,621,364,751,872,594,442]) (C [621,364,751,872,216,862,598])))),
  (25993590052962, (D 589 (D 872 (C [468,589,185,621,364,751,872]) (C [95,468,589,185,621,364,877])) (D 872 (C [594,442,185,621,364,751,872]) (C [95,594,442,185,621,364,877])))),
  (28192613308514, (D 589 (D 621 (C [95,468,589,185,621,364,877]) (C [95,468,589,626,243,364,877])) (D 621 (C [95,594,442,185,621,364,877]) (C [95,594,442,626,243,364,877])))),
  (25995737536610, (D 868 (C [95,594,442,185,621,868,863]) (D 872 (C [594,442,185,621,364,751,872]) (C [95,594,442,185,621,364,877])))),
  (28194760792162, (D 621 (D 868 (C [95,594,442,185,621,868,863]) (C [95,594,442,185,621,364,877])) (D 868 (C [95,594,442,626,243,868,863]) (C [95,594,442,626,243,364,877])))),
  (30393784047714, (D 617 (C [95,594,617,752,243,868,863]) (D 621 (C [95,594,442,185,621,868,863]) (C [95,594,442,626,243,868,863])))),
  (26032278313058, (D 575 (C [185,621,364,1003,746,202,575]) (D 580 (C [185,621,364,1003,746,580,442]) (C [621,364,1003,746,202,722,584])))),
  (26032345421922, (D 575 (D 746 (C [454,575,185,621,364,1003,746]) (C [81,454,575,185,621,364,751])) (D 746 (C [580,442,185,621,364,1003,746]) (C [81,580,442,185,621,364,751])))),
  (28231368677474, (D 575 (D 621 (C [81,454,575,185,621,364,751]) (C [81,454,575,626,243,364,751])) (D 621 (C [81,580,442,185,621,364,751]) (C [81,580,442,626,243,364,751])))),
  (26032412530786, (D 742 (C [81,580,442,185,621,742,723]) (D 746 (C [580,442,185,621,364,1003,746]) (C [81,580,442,185,621,364,751])))),
  (28231435786338, (D 603 (D 621 (D 742 (C [81,580,442,185,621,742,723]) (C [81,580,442,185,621,364,751])) (D 742 (C [81,580,442,626,243,742,723]) (C [81,580,442,626,243,364,751]))) (D 324 (D 728 (C [81,580,442,185,607,728,324]) (D 621 (D 742 (C [81,580,442,185,621,742,324]) (C [81,580,442,185,621,364,751])) (D 742 (C [81,580,442,626,243,742,324]) (C [81,580,442,626,243,364,751])))) (C [37,333,580,442,185,607,98])))),
  (30430459041890, (D 617 (C [81,580,617,1004,243,742,723]) (D 621 (C [81,580,442,185,621,742,723]) (C [81,580,442,626,243,742,723])))),
  (26987876030562, (D 858 (C [124,497,996,858,216,589,871]) (D 862 (C [124,497,996,228,363,862,871]) (C [124,497,996,228,867,589,871])))),
  (27056595507298, (D 337 (D 366 (D 858 (D 996 (C [124,497,996,858,216,337,871]) (C [124,1001,737,858,216,337,871])) (D 996 (C [124,497,996,228,867,337,871]) (C [124,1001,737,228,867,337,871]))) (D 858 (D 996 (C [124,497,996,858,216,337,871]) (C [124,1001,737,858,216,337,871])) (D 996 (C [124,497,996,228,867,337,871]) (C [124,1001,737,228,867,337,871])))) (D 366 (C [347,216,589,871,124,497,366]) (D 858 (D 996 (C [216,589,871,124,497,996,858]) (C [216,589,871,124,1001,737,858])) (D 996 (C [589,871,124,497,996,228,867]) (C [589,871,124,1001,737,228,867]))))))
]

private theorem pass66 : block66.all approved = true := by decide +kernel

private def block67 : List (Nat × Cert) := [
  (29255618762850, (D 871 (D 858 (C [124,1001,737,858,216,589,871]) (C [124,1001,737,228,867,589,871])) (D 858 (C [124,1001,737,858,216,876,619]) (C [124,1001,737,228,867,876,619])))),
  (27194034460770, (D 996 (C [124,497,996,858,216,589,871]) (D 1001 (C [124,1001,737,858,216,589,871]) (C [216,589,871,1006,350,737,858])))),
  (29393057716322, (D 871 (D 1001 (C [124,1001,737,858,216,589,871]) (C [216,589,871,1006,350,737,858])) (D 1001 (C [124,1001,737,858,216,876,619]) (C [216,876,619,1006,350,737,858])))),
  (28054101661794, (D 855 (C [878,243,364,1003,109,482,855]) (D 860 (C [722,878,243,364,1003,109,860]) (C [97,722,878,243,364,1003,865])))),
  (28122821138530, (D 466 (D 495 (D 860 (D 994 (C [722,878,243,994,604,109,860]) (C [722,878,243,364,1003,109,860])) (D 994 (C [97,722,878,243,994,604,865]) (C [97,722,878,243,364,1003,865]))) (C [97,722,878,243,364,499,466])) (D 495 (D 860 (D 994 (C [470,878,243,994,604,109,860]) (C [470,878,243,364,1003,109,860])) (D 994 (C [97,470,878,243,994,604,865]) (C [97,470,878,243,364,1003,865]))) (D 860 (D 994 (C [470,878,243,994,604,109,860]) (C [470,878,243,364,1003,109,860])) (D 994 (C [97,470,878,243,994,604,865]) (C [97,470,878,243,364,1003,865])))))),
  (30321844394082, (D 869 (D 860 (C [869,752,243,994,604,109,860]) (C [97,869,752,243,994,604,865])) (D 860 (C [722,878,243,994,604,109,860]) (C [97,722,878,243,994,604,865])))),
  (28260260092002, (D 994 (C [97,722,878,243,994,604,865]) (D 999 (C [97,722,878,999,483,604,865]) (C [97,722,878,243,364,1003,865])))),
  (30459283347554, (D 869 (D 994 (C [97,869,752,243,994,604,865]) (C [97,869,752,999,483,604,865])) (D 994 (C [97,722,878,243,994,604,865]) (C [97,722,878,999,483,604,865])))),
  (29257766246498, (D 858 (C [468,876,619,124,1001,737,858]) (D 863 (C [95,468,876,619,124,1001,863]) (C [876,619,124,1001,737,228,867])))),
  (29395205199970, (D 241 (D 1001 (D 858 (C [468,876,241,124,1001,737,858]) (C [95,468,876,241,124,1001,863])) (D 858 (C [468,876,241,1006,350,737,858]) (C [95,468,876,241,1006,350,863]))) (D 720 (C [876,619,124,245,170,452,720]) (D 212 (C [95,468,876,619,124,245,212]) (D 1001 (D 858 (C [216,876,619,124,1001,737,858]) (C [95,216,876,619,124,1001,863])) (D 858 (C [216,876,619,1006,350,737,858]) (C [95,216,876,619,1006,350,863]))))))),
  (29463924676706, (D 997 (C [95,468,876,997,229,350,863]) (D 1001 (C [95,468,876,619,124,1001,863]) (C [95,468,876,619,1006,350,863])))),
  (30323991877730, (D 856 (C [214,349,869,752,243,994,856]) (D 860 (C [109,860,869,752,243,994,604]) (C [349,869,752,243,994,604,865])))),
  (30461430831202, (D 112 (D 592 (D 93 (C [93,214,349,869,752,243,112]) (D 994 (D 856 (C [97,869,752,243,994,856,214]) (C [97,869,752,243,994,604,865])) (D 856 (C [97,869,752,999,483,856,214]) (C [97,869,752,999,483,604,865])))) (C [37,319,601,869,752,243,112])) (D 994 (D 856 (C [122,243,994,856,214,349,869]) (C [122,243,994,604,865,349,869])) (D 856 (C [122,999,483,856,214,349,869]) (C [122,999,483,604,865,349,869]))))),
  (30530150307938, (D 994 (C [856,214,349,869,752,243,994]) (D 999 (C [483,856,214,349,869,752,999]) (C [110,483,856,214,349,869,1004])))),
  (27128569763938, (D 718 (C [124,497,870,718,202,575,745]) (D 722 (C [124,497,870,214,349,722,745]) (C [124,497,870,214,727,575,745])))),
  (27130717247586, (D 323 (D 718 (D 870 (C [124,497,870,718,202,323,745]) (C [124,875,856,718,202,323,745])) (D 870 (C [124,497,870,214,727,323,745]) (C [124,875,856,214,727,323,745]))) (D 366 (C [333,202,575,745,124,497,366]) (D 1001 (D 718 (D 870 (C [202,575,745,124,497,870,718]) (C [202,575,745,124,875,856,718])) (D 870 (C [575,745,124,497,870,214,727]) (C [575,745,124,875,856,214,727]))) (C [37,333,202,575,745,1006,98])))))
]

private theorem pass67 : block67.all approved = true := by decide +kernel

private def block68 : List (Nat × Cert) := [
  (29329740503138, (D 745 (D 718 (C [124,875,856,718,202,575,745]) (C [124,875,856,214,727,575,745])) (D 718 (C [124,875,856,718,202,750,619]) (C [124,875,856,214,727,750,619])))),
  (27201584207970, (D 996 (C [124,497,996,732,202,575,745]) (D 1001 (C [124,1001,863,732,202,575,745]) (C [202,575,745,1006,350,863,732])))),
  (29400607463522, (D 745 (D 1001 (C [124,1001,863,732,202,575,745]) (C [202,575,745,1006,350,863,732])) (D 1001 (C [124,1001,863,732,202,750,619]) (C [202,750,619,1006,350,863,732])))),
  (28227041204322, (D 715 (C [715,752,243,364,877,95,468]) (D 720 (C [729,752,243,364,877,95,720]) (C [83,729,752,243,364,877,725])))),
  (28229188687970, (D 452 (D 495 (D 720 (D 868 (C [729,752,243,868,590,95,720]) (C [729,752,243,364,877,95,720])) (D 868 (C [83,729,752,243,868,590,725]) (C [83,729,752,243,364,877,725]))) (C [83,729,752,243,364,499,452])) (D 495 (D 720 (D 868 (C [456,752,243,868,590,95,720]) (C [456,752,243,364,877,95,720])) (D 868 (C [83,456,752,243,868,590,725]) (C [83,456,752,243,364,877,725]))) (D 720 (D 868 (C [456,752,243,868,590,95,720]) (C [456,752,243,364,877,95,720])) (D 868 (C [83,456,752,243,868,590,725]) (C [83,456,752,243,364,877,725])))))),
  (30428211943522, (D 743 (D 720 (C [743,1004,243,868,590,95,720]) (C [83,743,1004,243,868,590,725])) (D 720 (C [729,752,243,868,590,95,720]) (C [83,729,752,243,868,590,725])))),
  (28266769651810, (D 994 (C [83,715,752,243,994,604,739]) (D 999 (C [83,715,752,999,483,604,739]) (C [83,715,752,243,364,1003,739])))),
  (30465792907362, (D 743 (D 994 (C [83,743,878,243,994,604,739]) (C [83,743,878,999,483,604,739])) (D 994 (C [83,715,752,243,994,604,739]) (C [83,715,752,999,483,604,739])))),
  (29329807612002, (D 718 (C [454,750,619,124,875,856,718]) (D 723 (C [81,454,750,619,124,875,723]) (C [750,619,124,875,856,214,727])))),
  (29400674572386, (D 241 (D 198 (D 732 (D 1001 (C [454,750,241,124,1001,863,732]) (C [454,750,241,1006,350,863,732])) (D 1001 (C [81,454,750,241,124,1001,737]) (C [81,454,750,241,1006,350,737]))) (D 732 (D 1001 (C [202,750,241,124,1001,863,732]) (C [202,750,241,1006,350,863,732])) (D 1001 (C [81,202,750,241,124,1001,737]) (C [81,202,750,241,1006,350,737])))) (D 198 (C [81,454,750,619,124,245,198]) (D 732 (D 1001 (C [202,750,619,124,1001,863,732]) (C [202,750,619,1006,350,863,732])) (D 1001 (C [81,202,750,619,124,1001,737]) (C [81,202,750,619,1006,350,737])))))),
  (29469394049122, (D 997 (C [81,454,750,997,229,350,737]) (D 1001 (C [81,454,750,619,124,1001,737]) (C [81,454,750,619,1006,350,737])))),
  (30428279052386, (D 716 (C [200,335,743,1004,243,868,716]) (D 720 (C [95,720,743,1004,243,868,590]) (C [335,743,1004,243,868,590,725])))),
  (30465860016226, (D 112 (D 79 (C [79,200,335,743,878,243,112]) (D 578 (D 994 (D 730 (C [83,743,878,243,994,730,200]) (C [83,743,878,243,994,604,739])) (D 730 (C [83,743,878,999,483,730,200]) (C [83,743,878,999,483,604,739]))) (C [37,319,587,743,878,243,112]))) (D 994 (D 730 (C [122,243,994,730,200,335,743]) (C [122,243,994,604,739,335,743])) (D 730 (C [122,999,483,730,200,335,743]) (C [122,999,483,604,739,335,743]))))),
  (30534579492962, (D 994 (C [730,200,335,743,878,243,994]) (D 999 (C [483,730,200,335,743,878,999]) (C [110,483,730,200,335,743,1004])))),
  (27094211074146, (D 718 (C [124,497,870,718,202,736,745]) (D 722 (C [124,497,870,214,349,722,745]) (C [124,497,870,214,727,736,745])))),
  (27096358557794, (D 323 (D 366 (D 718 (D 870 (C [124,497,870,718,202,323,745]) (C [124,875,597,718,202,323,745])) (D 870 (C [124,497,870,214,727,323,745]) (C [124,875,597,214,727,323,745]))) (D 718 (D 870 (C [124,497,870,718,202,323,745]) (C [124,875,597,718,202,323,745])) (D 870 (C [124,497,870,214,727,323,745]) (C [124,875,597,214,727,323,745])))) (D 366 (C [333,202,736,745,124,497,366]) (D 718 (D 870 (C [202,736,745,124,497,870,718]) (C [202,736,745,124,875,597,718])) (D 870 (C [736,745,124,497,870,214,727]) (C [736,745,124,875,597,214,727]))))))
]

private theorem pass68 : block68.all approved = true := by decide +kernel

private def block69 : List (Nat × Cert) := [
  (29295381813346, (D 745 (D 718 (C [124,875,597,718,202,736,745]) (C [124,875,597,214,727,736,745])) (D 718 (C [124,875,597,718,202,750,997]) (C [124,875,597,214,727,750,997])))),
  (27200511514722, (D 996 (C [124,497,996,732,202,722,745]) (D 1001 (C [124,1001,611,732,202,722,745]) (C [202,722,745,1006,350,611,732])))),
  (29399534770274, (D 745 (D 1001 (C [124,1001,611,732,202,722,745]) (C [202,722,745,1006,350,611,732])) (D 1001 (C [124,1001,611,732,202,750,871]) (C [202,750,871,1006,350,611,732])))),
  (28192682514530, (D 715 (C [752,243,364,877,95,468,715]) (D 720 (C [582,752,243,364,877,95,720]) (C [83,582,752,243,364,877,725])))),
  (28194829998178, (D 452 (D 495 (D 994 (D 720 (D 868 (C [582,752,243,868,863,95,720]) (C [582,752,243,364,877,95,720])) (D 868 (C [83,582,752,243,868,863,725]) (C [83,582,752,243,364,877,725]))) (C [83,582,752,999,231,170,452])) (C [83,582,752,243,364,499,452])) (D 720 (D 868 (C [456,752,243,868,863,95,720]) (C [456,752,243,364,877,95,720])) (D 868 (C [83,456,752,243,868,863,725]) (C [83,456,752,243,364,877,725]))))),
  (30393853253730, (D 743 (D 720 (C [743,626,243,868,863,95,720]) (C [83,743,626,243,868,863,725])) (D 720 (C [582,752,243,868,863,95,720]) (C [83,582,752,243,868,863,725])))),
  (28265696958562, (D 994 (C [83,582,752,243,994,856,739]) (D 999 (C [83,582,752,999,483,856,739]) (C [83,582,752,243,364,1003,739])))),
  (30464720214114, (D 743 (D 994 (C [83,743,626,243,994,856,739]) (C [83,743,626,999,483,856,739])) (D 994 (C [83,582,752,243,994,856,739]) (C [83,582,752,999,483,856,739])))),
  (29295448922210, (D 718 (C [454,750,997,124,875,597,718]) (D 723 (C [81,454,750,997,124,875,723]) (C [750,997,124,875,597,214,727])))),
  (29399601879138, (D 241 (D 1001 (D 732 (C [454,750,241,124,1001,611,732]) (C [81,454,750,241,124,1001,737])) (D 732 (C [454,750,241,1006,350,611,732]) (C [81,454,750,241,1006,350,737]))) (D 198 (C [81,454,750,871,124,245,198]) (D 580 (C [750,871,124,245,170,438,580]) (D 1001 (D 732 (C [202,750,871,124,1001,611,732]) (C [81,202,750,871,124,1001,737])) (D 732 (C [202,750,871,1006,350,611,732]) (C [81,202,750,871,1006,350,737]))))))),
  (29468321355874, (D 997 (C [81,454,750,997,229,350,737]) (D 1001 (C [81,454,750,871,124,1001,737]) (C [81,454,750,871,1006,350,737])))),
  (30393920362594, (D 716 (C [200,335,743,626,243,868,716]) (D 720 (C [95,720,743,626,243,868,863]) (C [335,743,626,243,868,863,725])))),
  (30464787322978, (D 112 (D 79 (C [79,200,335,743,626,243,112]) (D 730 (D 994 (C [83,743,626,243,994,730,200]) (C [83,743,626,999,483,730,200])) (D 994 (C [83,743,626,243,994,856,739]) (C [83,743,626,999,483,856,739])))) (D 79 (D 730 (D 994 (C [200,335,743,122,243,994,730]) (C [200,335,743,122,999,483,730])) (D 994 (C [335,743,122,243,994,856,739]) (C [335,743,122,999,483,856,739]))) (D 730 (D 994 (C [83,743,122,243,994,730,200]) (C [83,743,122,999,483,730,200])) (D 994 (C [83,743,122,243,994,856,739]) (C [83,743,122,999,483,856,739])))))),
  (30533506799714, (D 994 (C [730,200,335,743,626,243,994]) (D 999 (C [483,730,200,335,743,626,999]) (C [110,483,730,200,335,743,1004])))),
  (27131893749858, (D 578 (C [124,497,744,578,188,596,619]) (D 582 (C [124,497,744,200,335,582,619]) (C [124,497,744,200,587,596,619])))),
  (27131960858722, (D 309 (D 578 (D 744 (C [124,497,744,578,188,309,619]) (C [124,749,730,578,188,309,619])) (D 744 (C [124,497,744,200,587,309,619]) (C [124,749,730,200,587,309,619]))) (D 1001 (D 366 (C [319,188,596,619,124,497,366]) (D 578 (D 744 (C [188,596,619,124,497,744,578]) (C [188,596,619,124,749,730,578])) (D 744 (C [596,619,124,497,744,200,587]) (C [596,619,124,749,730,200,587])))) (C [37,319,188,596,619,1006,98]))))
]

private theorem pass69 : block69.all approved = true := by decide +kernel

private def block70 : List (Nat × Cert) := [
  (29330984114274, (D 619 (D 578 (C [124,749,730,578,188,596,619]) (C [124,749,730,200,587,596,619])) (D 578 (C [124,749,730,578,188,624,871]) (C [124,749,730,200,587,624,871])))),
  (27201787631714, (D 996 (C [124,497,996,606,188,582,619]) (D 1001 (C [124,1001,863,606,188,582,619]) (C [188,582,619,1006,350,863,606])))),
  (29400810887266, (D 619 (D 1001 (C [124,1001,863,606,188,582,619]) (C [188,582,619,1006,350,863,606])) (D 1001 (C [124,1001,863,606,188,624,745]) (C [188,624,745,1006,350,863,606])))),
  (28231372871778, (D 575 (C [575,626,243,364,751,81,454]) (D 580 (C [603,626,243,364,751,81,580]) (C [69,603,626,243,364,751,585])))),
  (28231439980642, (D 438 (D 868 (D 495 (D 580 (D 742 (C [603,626,243,742,723,81,580]) (C [603,626,243,364,751,81,580])) (D 742 (C [69,603,626,243,742,723,585]) (C [69,603,626,243,364,751,585]))) (C [69,603,626,243,364,499,438])) (C [69,603,626,873,217,170,438])) (D 580 (D 742 (C [442,626,243,742,723,81,580]) (C [442,626,243,364,751,81,580])) (D 742 (C [69,442,626,243,742,723,585]) (C [69,442,626,243,364,751,585]))))),
  (30430463236194, (D 617 (D 580 (C [617,1004,243,742,723,81,580]) (C [69,617,1004,243,742,723,585])) (D 580 (C [603,626,243,742,723,81,580]) (C [69,603,626,243,742,723,585])))),
  (28266940569698, (D 994 (C [69,589,626,243,994,730,613]) (D 999 (C [69,589,626,999,483,730,613]) (C [69,589,626,243,364,1003,613])))),
  (30465963825250, (D 617 (D 994 (C [69,617,878,243,994,730,613]) (C [69,617,878,999,483,730,613])) (D 994 (C [69,589,626,243,994,730,613]) (C [69,589,626,999,483,730,613])))),
  (29330986211426, (D 578 (C [440,624,871,124,749,730,578]) (D 583 (C [67,440,624,871,124,749,583]) (C [624,871,124,749,730,200,587])))),
  (29400812984418, (D 184 (D 241 (D 606 (D 1001 (C [440,624,241,124,1001,863,606]) (C [440,624,241,1006,350,863,606])) (D 1001 (C [67,440,624,241,124,1001,611]) (C [67,440,624,241,1006,350,611]))) (C [67,440,624,745,124,245,184])) (D 241 (D 606 (D 1001 (C [188,624,241,124,1001,863,606]) (C [188,624,241,1006,350,863,606])) (D 1001 (C [67,188,624,241,124,1001,611]) (C [67,188,624,241,1006,350,611]))) (D 606 (D 1001 (C [188,624,745,124,1001,863,606]) (C [188,624,745,1006,350,863,606])) (D 1001 (C [67,188,624,745,124,1001,611]) (C [67,188,624,745,1006,350,611])))))),
  (29469532461154, (D 997 (C [67,440,624,997,229,350,611]) (D 1001 (C [67,440,624,745,124,1001,611]) (C [67,440,624,745,1006,350,611])))),
  (30430465333346, (D 576 (C [186,321,617,1004,243,742,576]) (D 580 (C [81,580,617,1004,243,742,723]) (C [321,617,1004,243,742,723,585])))),
  (30465965922402, (D 65 (D 112 (C [65,186,321,617,878,243,112]) (D 604 (D 994 (C [186,321,617,122,243,994,604]) (C [186,321,617,122,999,483,604])) (D 994 (C [321,617,122,243,994,730,613]) (C [321,617,122,999,483,730,613])))) (D 112 (D 604 (D 994 (C [69,617,878,243,994,604,186]) (C [69,617,878,999,483,604,186])) (D 994 (C [69,617,878,243,994,730,613]) (C [69,617,878,999,483,730,613]))) (D 604 (D 994 (C [69,617,122,243,994,604,186]) (C [69,617,122,999,483,604,186])) (D 994 (C [69,617,122,243,994,730,613]) (C [69,617,122,999,483,730,613])))))),
  (30534685399138, (D 994 (C [604,186,321,617,878,243,994]) (D 999 (C [483,604,186,321,617,878,999]) (C [110,483,604,186,321,617,1004])))),
  (24927329884258, (D 591 (C [628,497,744,879,97,470,591]) (D 596 (C [66,628,497,744,879,97,596]) (C [66,628,497,744,879,601,309])))),
  (24929477367906, (D 596 (D 870 (C [66,628,497,870,214,349,596]) (C [66,628,497,744,879,349,596])) (D 870 (C [66,628,497,870,214,601,309]) (C [66,628,497,744,879,601,309]))))
]

private theorem pass70 : block70.all approved = true := by decide +kernel

private def block71 : List (Nat × Cert) := [
  (27128500623458, (D 596 (D 619 (C [124,497,870,214,349,596,619]) (C [66,628,497,870,214,349,596])) (D 619 (C [124,497,870,214,601,309,619]) (C [66,628,497,870,214,601,309])))),
  (24931624851554, (D 870 (C [66,628,497,870,214,601,309]) (D 875 (C [66,628,875,471,214,601,309]) (C [66,628,497,744,879,601,309])))),
  (27130648107106, (D 619 (D 870 (C [124,497,870,214,601,309,619]) (C [124,875,471,214,601,309,619])) (D 870 (C [66,628,497,870,214,601,309]) (C [66,628,875,471,214,601,309])))),
  (29329671362658, (D 619 (C [124,875,471,214,601,309,619]) (D 624 (C [124,875,471,214,601,624,745]) (C [66,628,875,471,214,601,309])))),
  (24932799256674, (D 577 (C [628,497,870,753,83,456,577]) (D 582 (C [66,628,497,870,753,83,582]) (C [66,628,497,870,753,587,309])))),
  (24932866365538, (D 582 (D 744 (C [66,628,497,744,200,335,582]) (C [66,628,497,870,753,335,582])) (D 744 (C [66,628,497,744,200,587,309]) (C [66,628,497,870,753,587,309])))),
  (27131889621090, (D 582 (D 619 (C [124,497,744,200,335,582,619]) (C [66,628,497,744,200,335,582])) (D 619 (C [124,497,744,200,587,309,619]) (C [66,628,497,744,200,587,309])))),
  (24932933474402, (D 744 (C [66,628,497,744,200,587,309]) (D 749 (C [66,628,749,457,200,587,309]) (C [66,628,497,870,753,587,309])))),
  (27131956729954, (D 596 (D 619 (D 744 (C [124,497,744,200,587,309,619]) (C [124,749,457,200,587,309,619])) (D 744 (C [66,628,497,744,200,587,309]) (C [66,628,749,457,200,587,309]))) (D 721 (C [66,600,721,457,200,587,309]) (D 619 (D 744 (C [124,497,744,200,587,309,619]) (C [124,749,457,200,587,309,619])) (D 744 (C [66,628,497,744,200,587,309]) (C [66,628,749,457,200,587,309])))))),
  (29330979985506, (D 619 (C [124,749,457,200,587,309,619]) (D 624 (C [124,749,457,200,587,624,871]) (C [66,628,749,457,200,587,309])))),
  (26025768818786, (D 589 (C [185,621,364,1003,872,216,589]) (D 594 (C [185,621,364,1003,872,594,442]) (C [621,364,1003,872,216,715,598])))),
  (26027916302434, (D 112 (D 580 (C [37,333,580,442,185,621,112]) (D 589 (D 872 (C [468,589,185,621,112,1003,872]) (C [95,468,589,185,621,112,877])) (D 872 (C [594,442,185,621,112,1003,872]) (C [95,594,442,185,621,112,877])))) (D 589 (D 872 (C [468,589,185,621,364,121,872]) (C [95,468,589,185,621,364,877])) (D 872 (C [594,442,185,621,364,121,872]) (C [95,594,442,185,621,364,877]))))),
  (28226939557986, (D 589 (D 621 (C [95,468,589,185,621,364,877]) (C [95,468,589,626,243,364,877])) (D 621 (C [95,594,442,185,621,364,877]) (C [95,594,442,626,243,364,877])))),
  (26030063786082, (D 868 (C [95,594,442,185,621,868,716]) (D 872 (C [594,442,185,621,364,1003,872]) (C [95,594,442,185,621,364,877])))),
  (28229087041634, (D 338 (D 621 (D 868 (C [95,594,442,185,621,868,338]) (C [95,594,442,185,621,364,877])) (D 868 (C [95,594,442,626,243,868,338]) (C [95,594,442,626,243,364,877]))) (D 603 (D 621 (D 868 (C [594,442,185,621,868,716,95]) (C [594,442,185,621,364,877,95])) (D 868 (C [594,442,626,243,868,716,95]) (C [594,442,626,243,364,877,95]))) (C [37,347,594,442,185,607,98])))),
  (30428110297186, (D 617 (C [95,594,617,1004,243,868,716]) (D 621 (C [95,594,442,185,621,868,716]) (C [95,594,442,626,243,868,716]))))
]

private theorem pass71 : block71.all approved = true := by decide +kernel

private def block72 : List (Nat × Cert) := [
  (26032278378594, (D 575 (C [185,621,364,1003,746,202,575]) (D 580 (C [185,621,364,1003,746,580,442]) (C [621,364,1003,746,202,722,584])))),
  (26032345487458, (D 575 (D 746 (C [454,575,185,621,364,1003,746]) (C [81,454,575,185,621,364,751])) (D 746 (C [580,442,185,621,364,1003,746]) (C [81,580,442,185,621,364,751])))),
  (28231368743010, (D 575 (D 621 (C [81,454,575,185,621,364,751]) (C [81,454,575,626,243,364,751])) (D 621 (C [81,580,442,185,621,364,751]) (C [81,580,442,626,243,364,751])))),
  (26032412596322, (D 742 (C [81,580,442,185,621,742,723]) (D 746 (C [580,442,185,621,364,1003,746]) (C [81,580,442,185,621,364,751])))),
  (28231435851874, (D 603 (D 621 (D 742 (C [81,580,442,185,621,742,723]) (C [81,580,442,185,621,364,751])) (D 742 (C [81,580,442,626,243,742,723]) (C [81,580,442,626,243,364,751]))) (D 324 (D 728 (C [81,580,442,185,607,728,324]) (D 621 (D 742 (C [81,580,442,185,621,742,324]) (C [81,580,442,185,621,364,751])) (D 742 (C [81,580,442,626,243,742,324]) (C [81,580,442,626,243,364,751])))) (C [37,333,580,442,185,607,98])))),
  (30430459107426, (D 617 (C [81,580,617,1004,243,742,723]) (D 621 (C [81,580,442,185,621,742,723]) (C [81,580,442,626,243,742,723])))),
  (27128569829474, (D 718 (C [124,497,870,718,202,575,745]) (D 722 (C [124,497,870,214,349,722,745]) (C [124,497,870,214,727,575,745])))),
  (27130717313122, (D 718 (D 870 (C [124,497,870,718,202,575,745]) (C [124,875,471,718,202,575,745])) (D 870 (C [124,497,870,214,727,575,745]) (C [124,875,471,214,727,575,745])))),
  (29329740568674, (D 718 (D 745 (C [124,875,471,718,202,575,745]) (C [124,875,471,718,202,750,619])) (D 745 (C [124,875,471,214,727,575,745]) (C [124,875,471,214,727,750,619])))),
  (27201584273506, (D 996 (C [124,497,996,732,202,575,745]) (D 1001 (C [124,1001,863,732,202,575,745]) (C [202,575,745,1006,350,863,732])))),
  (29400607529058, (D 98 (D 745 (D 1001 (C [863,732,202,575,745,124,1001]) (C [98,863,732,202,575,745,1006])) (D 1001 (C [863,732,202,750,619,124,1001]) (C [98,863,732,202,750,619,1006]))) (D 454 (D 745 (D 1001 (C [107,732,202,575,745,124,1001]) (C [107,732,202,575,745,1006,350])) (D 1001 (C [107,732,202,750,619,124,1001]) (C [107,732,202,750,619,1006,350]))) (C [84,107,732,202,575,458,467])))),
  (28227041269858, (D 715 (C [752,243,364,877,95,468,715]) (D 720 (C [456,752,243,364,877,95,720]) (C [83,456,752,243,364,877,725])))),
  (28229188753506, (D 720 (D 868 (C [456,752,243,868,590,95,720]) (C [456,752,243,364,877,95,720])) (D 868 (C [83,456,752,243,868,590,725]) (C [83,456,752,243,364,877,725])))),
  (30428212009058, (D 720 (D 743 (C [743,1004,243,868,590,95,720]) (C [456,752,243,868,590,95,720])) (D 743 (C [83,743,1004,243,868,590,725]) (C [83,456,752,243,868,590,725])))),
  (28266769717346, (D 994 (C [83,456,752,243,994,604,739]) (D 999 (C [83,456,752,999,483,604,739]) (C [83,456,752,243,364,1003,739])))),
  (30465792972898, (D 743 (D 994 (C [83,743,878,243,994,604,739]) (C [83,743,878,999,483,604,739])) (D 994 (C [83,456,752,243,994,604,739]) (C [83,456,752,999,483,604,739]))))
]

private theorem pass72 : block72.all approved = true := by decide +kernel

private def block73 : List (Nat × Cert) := [
  (29329807677538, (D 718 (C [454,750,619,124,875,471,718]) (D 723 (C [81,454,750,619,124,875,723]) (C [750,619,124,875,471,214,727])))),
  (29400674637922, (D 198 (D 241 (D 732 (D 1001 (C [454,750,241,124,1001,863,732]) (C [454,750,241,1006,350,863,732])) (D 1001 (C [81,454,750,241,124,1001,737]) (C [81,454,750,241,1006,350,737]))) (C [81,454,750,619,124,245,198])) (D 241 (D 732 (D 1001 (C [202,750,241,124,1001,863,732]) (C [202,750,241,1006,350,863,732])) (D 1001 (C [81,202,750,241,124,1001,737]) (C [81,202,750,241,1006,350,737]))) (D 732 (D 1001 (C [202,750,619,124,1001,863,732]) (C [202,750,619,1006,350,863,732])) (D 1001 (C [81,202,750,619,124,1001,737]) (C [81,202,750,619,1006,350,737])))))),
  (29469394114658, (D 997 (C [81,454,750,997,229,350,737]) (D 1001 (C [81,454,750,619,124,1001,737]) (C [81,454,750,619,1006,350,737])))),
  (30428279117922, (D 716 (C [200,335,743,1004,243,868,716]) (D 720 (C [95,720,743,1004,243,868,590]) (C [335,743,1004,243,868,590,725])))),
  (30465860081762, (D 79 (D 112 (C [79,200,335,743,878,243,112]) (D 495 (D 578 (D 730 (D 994 (C [200,335,743,122,243,994,730]) (C [200,335,743,122,999,483,730])) (D 994 (C [335,743,122,243,994,604,739]) (C [335,743,122,999,483,604,739]))) (D 730 (D 994 (C [743,122,243,994,730,200,335]) (C [743,122,999,483,730,200,335])) (D 994 (C [743,122,243,994,604,739,335]) (C [743,122,999,483,604,739,335])))) (C [79,200,335,743,500,467,84]))) (D 112 (D 578 (D 495 (D 730 (D 994 (C [83,743,878,243,994,730,200]) (C [83,743,878,999,483,730,200])) (D 994 (C [83,743,878,243,994,604,739]) (C [83,743,878,999,483,604,739]))) (D 730 (D 994 (C [83,743,500,243,994,730,200]) (C [83,743,500,999,483,730,200])) (D 994 (C [83,743,500,243,994,604,739]) (C [83,743,500,999,483,604,739])))) (C [37,319,587,743,878,243,112])) (D 495 (D 578 (D 730 (D 994 (C [83,743,122,243,994,730,200]) (C [83,743,122,999,483,730,200])) (D 994 (C [83,743,122,243,994,604,739]) (C [83,743,122,999,483,604,739]))) (D 730 (D 994 (C [743,122,243,994,730,200,83]) (C [743,122,999,483,730,200,83])) (D 994 (C [743,122,243,994,604,739,83]) (C [743,122,999,483,604,739,83])))) (D 578 (D 730 (D 994 (C [83,743,122,243,994,730,200]) (C [83,743,122,999,483,730,200])) (D 994 (C [83,743,122,243,994,604,739]) (C [83,743,122,999,483,604,739]))) (C [37,319,587,743,500,467,84])))))),
  (30534579558498, (D 994 (C [730,200,335,743,878,243,994]) (D 999 (C [483,730,200,335,743,878,999]) (C [110,483,730,200,335,743,1004])))),
  (27131893815394, (D 578 (C [124,497,744,578,188,596,619]) (D 582 (C [124,497,744,200,335,582,619]) (C [124,497,744,200,587,596,619])))),
  (27131960924258, (D 578 (D 744 (C [124,497,744,578,188,596,619]) (C [124,749,457,578,188,596,619])) (D 744 (C [124,497,744,200,587,596,619]) (C [124,749,457,200,587,596,619])))),
  (29330984179810, (D 578 (D 619 (C [124,749,457,578,188,596,619]) (C [124,749,457,578,188,624,871])) (D 619 (C [124,749,457,200,587,596,619]) (C [124,749,457,200,587,624,871])))),
  (27201787697250, (D 996 (C [124,497,996,606,188,582,619]) (D 1001 (C [124,1001,863,606,188,582,619]) (C [188,582,619,1006,350,863,606])))),
  (29400810952802, (D 98 (D 619 (D 1001 (C [863,606,188,582,619,124,1001]) (C [98,863,606,188,582,619,1006])) (D 1001 (C [863,606,188,624,745,124,1001]) (C [98,863,606,188,624,745,1006]))) (D 440 (D 619 (D 1001 (C [107,606,188,582,619,124,1001]) (C [107,606,188,582,619,1006,350])) (D 1001 (C [107,606,188,624,745,124,1001]) (C [107,606,188,624,745,1006,350]))) (C [84,107,606,188,582,444,467])))),
  (28231372937314, (D 575 (C [626,243,364,751,81,454,575]) (D 580 (C [442,626,243,364,751,81,580]) (C [69,442,626,243,364,751,585])))),
  (28231440046178, (D 580 (D 742 (C [442,626,243,742,723,81,580]) (C [442,626,243,364,751,81,580])) (D 742 (C [69,442,626,243,742,723,585]) (C [69,442,626,243,364,751,585])))),
  (30430463301730, (D 580 (D 617 (C [617,1004,243,742,723,81,580]) (C [442,626,243,742,723,81,580])) (D 617 (C [69,617,1004,243,742,723,585]) (C [69,442,626,243,742,723,585])))),
  (28266940635234, (D 994 (C [69,442,626,243,994,730,613]) (D 999 (C [69,442,626,999,483,730,613]) (C [69,442,626,243,364,1003,613])))),
  (30465963890786, (D 617 (D 994 (C [69,617,878,243,994,730,613]) (C [69,617,878,999,483,730,613])) (D 994 (C [69,442,626,243,994,730,613]) (C [69,442,626,999,483,730,613]))))
]

private theorem pass73 : block73.all approved = true := by decide +kernel

private def block74 : List (Nat × Cert) := [
  (29330986276962, (D 578 (C [440,624,871,124,749,457,578]) (D 583 (C [67,440,624,871,124,749,583]) (C [624,871,124,749,457,200,587])))),
  (29400813049954, (D 184 (D 241 (D 606 (D 1001 (C [440,624,241,124,1001,863,606]) (C [440,624,241,1006,350,863,606])) (D 1001 (C [67,440,624,241,124,1001,611]) (C [67,440,624,241,1006,350,611]))) (C [67,440,624,745,124,245,184])) (D 241 (D 606 (D 1001 (C [188,624,241,124,1001,863,606]) (C [188,624,241,1006,350,863,606])) (D 1001 (C [67,188,624,241,124,1001,611]) (C [67,188,624,241,1006,350,611]))) (D 606 (D 1001 (C [188,624,745,124,1001,863,606]) (C [188,624,745,1006,350,863,606])) (D 1001 (C [67,188,624,745,124,1001,611]) (C [67,188,624,745,1006,350,611])))))),
  (29469532526690, (D 997 (C [67,440,624,997,229,350,611]) (D 1001 (C [67,440,624,745,124,1001,611]) (C [67,440,624,745,1006,350,611])))),
  (30430465398882, (D 576 (C [186,321,617,1004,243,742,576]) (D 580 (C [81,580,617,1004,243,742,723]) (C [321,617,1004,243,742,723,585])))),
  (30465965987938, (D 65 (D 112 (C [65,186,321,617,878,243,112]) (D 495 (D 604 (D 994 (C [186,321,617,122,243,994,604]) (C [186,321,617,122,999,483,604])) (D 994 (C [321,617,122,243,994,730,613]) (C [321,617,122,999,483,730,613]))) (C [65,186,321,617,500,467,84]))) (D 604 (D 994 (C [69,617,878,243,994,604,186]) (C [69,617,878,999,483,604,186])) (D 994 (C [69,617,878,243,994,730,613]) (C [69,617,878,999,483,730,613]))))),
  (30534685464674, (D 994 (C [604,186,321,617,878,243,994]) (D 999 (C [483,604,186,321,617,878,999]) (C [110,483,604,186,321,617,1004])))),
  (24893003668578, (D 591 (C [628,371,996,879,97,722,591]) (D 596 (C [66,628,371,996,879,97,596]) (C [66,628,371,996,879,601,435])))),
  (24895151152226, (D 240 (D 596 (D 870 (C [66,628,371,870,214,475,596]) (C [66,628,371,240,879,475,596])) (D 870 (C [66,628,371,870,214,601,435]) (C [66,628,371,240,879,601,435]))) (D 577 (D 596 (D 870 (C [66,628,245,870,214,475,596]) (C [66,628,245,996,879,475,596])) (D 870 (C [66,628,245,870,214,601,435]) (C [66,628,245,996,879,601,435]))) (C [66,628,245,156,326,587,435])))),
  (27094174407778, (D 596 (D 619 (C [124,371,870,214,475,596,619]) (C [66,628,371,870,214,475,596])) (D 619 (C [124,371,870,214,601,435,619]) (C [66,628,371,870,214,601,435])))),
  (24897298635874, (D 870 (C [66,628,371,870,214,601,435]) (D 875 (C [66,628,875,723,214,601,435]) (C [66,628,371,996,879,601,435])))),
  (27096321891426, (D 340 (D 610 (D 619 (D 870 (C [124,371,870,214,601,435,619]) (C [124,875,723,214,601,435,619])) (D 870 (C [66,628,371,870,214,601,435]) (C [66,628,875,723,214,601,435]))) (C [66,614,231,156,340,601,435])) (D 619 (D 870 (C [124,371,870,214,601,435,619]) (C [124,875,345,214,601,435,619])) (D 870 (C [66,628,371,870,214,601,435]) (C [66,628,875,345,214,601,435]))))),
  (29295345146978, (D 619 (C [124,875,723,214,601,435,619]) (D 624 (C [124,875,723,214,601,624,997]) (C [66,628,875,723,214,601,435])))),
  (24932799224930, (D 577 (C [628,371,870,753,83,729,577]) (D 582 (C [66,628,371,870,753,83,582]) (C [66,628,371,870,753,587,435])))),
  (24932866333794, (D 582 (D 744 (C [66,628,371,744,200,461,582]) (C [66,628,371,870,753,461,582])) (D 744 (C [66,628,371,744,200,587,435]) (C [66,628,371,870,753,587,435])))),
  (27131889589346, (D 582 (D 619 (C [124,371,744,200,461,582,619]) (C [66,628,371,744,200,461,582])) (D 619 (C [124,371,744,200,587,435,619]) (C [66,628,371,744,200,587,435])))),
  (24932933442658, (D 744 (C [66,628,371,744,200,587,435]) (D 749 (C [66,628,749,730,200,587,435]) (C [66,628,371,870,753,587,435]))))
]

private theorem pass74 : block74.all approved = true := by decide +kernel

private def block75 : List (Nat × Cert) := [
  (27131956698210, (D 596 (D 619 (D 744 (C [124,371,744,200,587,435,619]) (C [124,749,730,200,587,435,619])) (D 744 (C [66,628,371,744,200,587,435]) (C [66,628,749,730,200,587,435]))) (D 326 (C [66,600,217,156,326,587,435]) (D 721 (C [66,600,721,331,200,587,435]) (D 619 (D 744 (C [124,371,744,200,587,435,619]) (C [124,749,331,200,587,435,619])) (D 744 (C [66,628,371,744,200,587,435]) (C [66,628,749,331,200,587,435]))))))),
  (29330979953762, (D 619 (C [124,749,730,200,587,435,619]) (D 624 (C [124,749,730,200,587,624,871]) (C [66,628,749,730,200,587,435])))),
  (25991442603106, (D 589 (C [185,621,490,751,872,216,589]) (D 594 (C [185,621,490,751,872,594,316]) (C [621,490,751,872,216,463,598])))),
  (25993590086754, (D 589 (D 872 (C [342,589,185,621,490,751,872]) (C [95,342,589,185,621,490,877])) (D 872 (C [594,316,185,621,490,751,872]) (C [95,594,316,185,621,490,877])))),
  (28192613342306, (D 589 (D 621 (C [95,342,589,185,621,490,877]) (C [95,342,589,626,243,490,877])) (D 621 (C [95,594,316,185,621,490,877]) (C [95,594,316,626,243,490,877])))),
  (25995737570402, (D 868 (C [95,594,316,185,621,868,464]) (D 872 (C [594,316,185,621,490,751,872]) (C [95,594,316,185,621,490,877])))),
  (28194760825954, (D 621 (D 868 (C [95,594,316,185,621,868,464]) (C [95,594,316,185,621,490,877])) (D 868 (C [95,594,316,626,243,868,464]) (C [95,594,316,626,243,490,877])))),
  (30393784081506, (D 617 (C [95,594,617,752,243,868,464]) (D 621 (C [95,594,316,185,621,868,464]) (C [95,594,316,626,243,868,464])))),
  (26032278346850, (D 575 (C [185,621,490,1003,746,202,575]) (D 580 (C [185,621,490,1003,746,580,316]) (C [621,490,1003,746,202,449,584])))),
  (26032345455714, (D 575 (D 746 (C [328,575,185,621,490,1003,746]) (C [81,328,575,185,621,490,751])) (D 746 (C [580,316,185,621,490,1003,746]) (C [81,580,316,185,621,490,751])))),
  (28231368711266, (D 575 (D 621 (C [81,328,575,185,621,490,751]) (C [81,328,575,626,243,490,751])) (D 621 (C [81,580,316,185,621,490,751]) (C [81,580,316,626,243,490,751])))),
  (26032412564578, (D 742 (C [81,580,316,185,621,742,450]) (D 746 (C [580,316,185,621,490,1003,746]) (C [81,580,316,185,621,490,751])))),
  (28231435820130, (D 603 (D 621 (D 742 (C [81,580,316,185,621,742,450]) (C [81,580,316,185,621,490,751])) (D 742 (C [81,580,316,626,243,742,450]) (C [81,580,316,626,243,490,751]))) (D 728 (C [81,580,316,185,607,728,450]) (D 621 (D 742 (C [81,580,316,185,621,742,450]) (C [81,580,316,185,621,490,751])) (D 742 (C [81,580,316,626,243,742,450]) (C [81,580,316,626,243,490,751])))))),
  (30430459075682, (D 617 (C [81,580,617,1004,243,742,450]) (D 621 (C [81,580,316,185,621,742,450]) (C [81,580,316,626,243,742,450])))),
  (27094211107938, (D 718 (C [124,371,870,718,202,449,745]) (D 722 (C [124,371,870,214,475,722,745]) (C [124,371,870,214,727,449,745])))),
  (27096358591586, (D 718 (D 870 (C [124,371,870,718,202,449,745]) (C [124,875,597,718,202,449,745])) (D 870 (C [124,371,870,214,727,449,745]) (C [124,875,597,214,727,449,745]))))
]

private theorem pass75 : block75.all approved = true := by decide +kernel

private def block76 : List (Nat × Cert) := [
  (29295381847138, (D 718 (D 745 (C [124,875,597,718,202,449,745]) (C [124,875,597,718,202,750,997])) (D 745 (C [124,875,597,214,727,449,745]) (C [124,875,597,214,727,750,997])))),
  (27200511548514, (D 996 (C [124,371,996,732,202,449,745]) (D 1001 (C [124,1001,611,732,202,449,745]) (C [202,449,745,1006,476,611,732])))),
  (29399534804066, (D 745 (D 1001 (C [124,1001,611,732,202,449,745]) (C [202,449,745,1006,476,611,732])) (D 1001 (C [124,1001,611,732,202,750,871]) (C [202,750,871,1006,476,611,732])))),
  (28192682548322, (D 715 (C [752,243,490,877,95,342,715]) (D 720 (C [582,752,243,490,877,95,720]) (C [83,582,752,243,490,877,725])))),
  (28194830031970, (D 720 (D 868 (C [582,752,243,868,464,95,720]) (C [582,752,243,490,877,95,720])) (D 868 (C [83,582,752,243,868,464,725]) (C [83,582,752,243,490,877,725])))),
  (30393853287522, (D 720 (D 743 (C [743,626,243,868,464,95,720]) (C [582,752,243,868,464,95,720])) (D 743 (C [83,743,626,243,868,464,725]) (C [83,582,752,243,868,464,725])))),
  (28265696992354, (D 994 (C [83,582,752,243,994,856,739]) (D 999 (C [83,582,752,999,357,856,739]) (C [83,582,752,243,490,1003,739])))),
  (30464720247906, (D 226 (D 451 (C [83,582,451,474,217,226,739]) (D 743 (D 994 (C [83,743,626,243,994,226,739]) (C [83,743,626,999,357,226,739])) (D 994 (C [83,582,752,243,994,226,739]) (C [83,582,752,999,357,226,739])))) (D 743 (D 994 (C [83,743,626,243,994,856,739]) (C [83,743,626,999,231,856,739])) (D 994 (C [83,582,752,243,994,856,739]) (C [83,582,752,999,231,856,739]))))),
  (29295448956002, (D 718 (C [328,750,997,124,875,597,718]) (D 723 (C [81,328,750,997,124,875,723]) (C [750,997,124,875,597,214,727])))),
  (29399601912930, (D 198 (D 241 (D 493 (C [81,328,750,493,474,217,198]) (D 580 (D 732 (D 1001 (C [328,750,241,124,1001,611,732]) (C [328,750,241,1006,476,611,732])) (D 1001 (C [81,328,750,241,124,1001,737]) (C [81,328,750,241,1006,476,737]))) (D 732 (D 1001 (C [328,750,241,124,1001,611,732]) (C [328,750,241,1006,476,611,732])) (D 1001 (C [81,328,750,241,124,1001,737]) (C [81,328,750,241,1006,476,737]))))) (C [81,328,750,871,124,245,198])) (D 241 (D 493 (D 580 (C [750,493,474,217,156,312,580]) (D 732 (D 1001 (C [202,750,241,124,1001,611,732]) (C [202,750,241,1006,476,611,732])) (D 1001 (C [81,202,750,241,124,1001,737]) (C [81,202,750,241,1006,476,737])))) (D 580 (D 732 (D 1001 (C [202,750,241,124,1001,611,732]) (C [202,750,241,1006,476,611,732])) (D 1001 (C [81,202,750,241,124,1001,737]) (C [81,202,750,241,1006,476,737]))) (D 732 (D 1001 (C [202,750,241,124,1001,611,732]) (C [202,750,241,1006,476,611,732])) (D 1001 (C [81,202,750,241,124,1001,737]) (C [81,202,750,241,1006,476,737]))))) (D 580 (C [750,871,124,245,156,312,580]) (D 493 (D 732 (D 1001 (C [202,750,493,124,1001,611,732]) (C [202,750,493,1006,476,611,732])) (D 1001 (C [81,202,750,493,124,1001,737]) (C [81,202,750,493,1006,476,737]))) (D 732 (D 1001 (C [202,750,871,124,1001,611,732]) (C [202,750,871,1006,476,611,732])) (D 1001 (C [81,202,750,871,124,1001,737]) (C [81,202,750,871,1006,476,737])))))))),
  (29468321389666, (D 997 (C [81,328,750,997,229,476,737]) (D 1001 (C [81,328,750,871,124,1001,737]) (C [81,328,750,871,1006,476,737])))),
  (30393920396386, (D 716 (C [200,461,743,626,243,868,716]) (D 720 (C [95,720,743,626,243,868,464]) (C [461,743,626,243,868,464,725])))),
  (30464787356770, (D 79 (D 112 (C [79,200,461,743,626,243,112]) (D 730 (D 994 (C [200,461,743,122,243,994,730]) (C [200,461,743,122,999,357,730])) (D 994 (C [461,743,122,243,994,856,739]) (C [461,743,122,999,357,856,739])))) (D 112 (D 730 (D 994 (C [83,743,626,243,994,730,200]) (C [83,743,626,999,357,730,200])) (D 994 (C [83,743,626,243,994,856,739]) (C [83,743,626,999,357,856,739]))) (D 730 (D 994 (C [83,743,122,243,994,730,200]) (C [83,743,122,999,357,730,200])) (D 994 (C [83,743,122,243,994,856,739]) (C [83,743,122,999,357,856,739])))))),
  (30533506833506, (D 994 (C [730,200,461,743,626,243,994]) (D 999 (C [357,730,200,461,743,626,999]) (C [110,357,730,200,461,743,1004])))),
  (27131893783650, (D 578 (C [124,371,744,578,188,435,619]) (D 582 (C [124,371,744,200,461,582,619]) (C [124,371,744,200,587,435,619])))),
  (27131960892514, (D 578 (D 744 (C [124,371,744,578,188,435,619]) (C [124,749,730,578,188,435,619])) (D 744 (C [124,371,744,200,587,435,619]) (C [124,749,730,200,587,435,619]))))
]

private theorem pass76 : block76.all approved = true := by decide +kernel

private def block77 : List (Nat × Cert) := [
  (29330984148066, (D 578 (D 619 (C [124,749,730,578,188,435,619]) (C [124,749,730,578,188,624,871])) (D 619 (C [124,749,730,200,587,435,619]) (C [124,749,730,200,587,624,871])))),
  (27201787665506, (D 996 (C [124,371,996,606,188,435,619]) (D 1001 (C [124,1001,863,606,188,435,619]) (C [188,435,619,1006,476,863,606])))),
  (29400810921058, (D 619 (D 1001 (C [124,1001,863,606,188,435,619]) (C [188,435,619,1006,476,863,606])) (D 1001 (C [124,1001,863,606,188,624,745]) (C [188,624,745,1006,476,863,606])))),
  (28231372905570, (D 575 (C [575,626,243,490,751,81,328]) (D 580 (C [603,626,243,490,751,81,580]) (C [69,603,626,243,490,751,585])))),
  (28231440014434, (D 580 (D 742 (C [603,626,243,742,450,81,580]) (C [603,626,243,490,751,81,580])) (D 742 (C [69,603,626,243,742,450,585]) (C [69,603,626,243,490,751,585])))),
  (30430463269986, (D 580 (D 617 (C [617,1004,243,742,450,81,580]) (C [603,626,243,742,450,81,580])) (D 617 (C [69,617,1004,243,742,450,585]) (C [69,603,626,243,742,450,585])))),
  (28266940603490, (D 994 (C [69,589,626,243,994,730,613]) (D 999 (C [69,589,626,999,357,730,613]) (C [69,589,626,243,490,1003,613])))),
  (30465963859042, (D 226 (D 437 (C [69,589,437,460,203,226,613]) (D 617 (D 994 (C [69,617,878,243,994,226,613]) (C [69,617,878,999,357,226,613])) (D 994 (C [69,589,626,243,994,226,613]) (C [69,589,626,999,357,226,613])))) (D 617 (D 994 (C [69,617,878,243,994,730,613]) (C [69,617,878,999,231,730,613])) (D 994 (C [69,589,626,243,994,730,613]) (C [69,589,626,999,231,730,613]))))),
  (29330986245218, (D 578 (C [314,624,871,124,749,730,578]) (D 583 (C [67,314,624,871,124,749,583]) (C [624,871,124,749,730,200,587])))),
  (29400813018210, (D 184 (D 241 (D 493 (C [67,314,624,493,460,203,184]) (D 606 (D 1001 (C [314,624,241,124,1001,863,606]) (C [314,624,241,1006,476,863,606])) (D 1001 (C [67,314,624,241,124,1001,611]) (C [67,314,624,241,1006,476,611])))) (C [67,314,624,745,124,245,184])) (D 606 (D 1001 (C [188,624,745,124,1001,863,606]) (C [188,624,745,1006,476,863,606])) (D 1001 (C [67,188,624,745,124,1001,611]) (C [67,188,624,745,1006,476,611]))))),
  (29469532494946, (D 997 (C [67,314,624,997,229,476,611]) (D 1001 (C [67,314,624,745,124,1001,611]) (C [67,314,624,745,1006,476,611])))),
  (30430465367138, (D 576 (C [186,447,617,1004,243,742,576]) (D 580 (C [81,580,617,1004,243,742,450]) (C [447,617,1004,243,742,450,585])))),
  (30465965956194, (D 65 (D 112 (C [65,186,447,617,878,243,112]) (D 604 (D 994 (C [186,447,617,122,243,994,604]) (C [186,447,617,122,999,357,604])) (D 994 (C [447,617,122,243,994,730,613]) (C [447,617,122,999,357,730,613])))) (D 112 (D 604 (D 994 (C [69,617,878,243,994,604,186]) (C [69,617,878,999,357,604,186])) (D 994 (C [69,617,878,243,994,730,613]) (C [69,617,878,999,357,730,613]))) (D 604 (D 994 (C [69,617,122,243,994,604,186]) (C [69,617,122,999,357,604,186])) (D 994 (C [69,617,122,243,994,730,613]) (C [69,617,122,999,357,730,613])))))),
  (30534685432930, (D 994 (C [604,186,447,617,878,243,994]) (D 999 (C [357,604,186,447,617,878,999]) (C [110,357,604,186,447,617,1004])))),
  (24932799258722, (D 577 (C [628,497,870,753,83,456,577]) (D 582 (C [66,628,497,870,753,83,582]) (C [66,628,497,870,753,587,309])))),
  (24932866367586, (D 582 (D 744 (C [66,628,497,744,200,335,582]) (C [66,628,497,870,753,335,582])) (D 744 (C [66,628,497,744,200,587,309]) (C [66,628,497,870,753,587,309]))))
]

private theorem pass77 : block77.all approved = true := by decide +kernel

private def block78 : List (Nat × Cert) := [
  (27131889623138, (D 582 (D 619 (C [124,497,744,200,335,582,619]) (C [66,628,497,744,200,335,582])) (D 619 (C [124,497,744,200,587,309,619]) (C [66,628,497,744,200,587,309])))),
  (24932933476450, (D 744 (C [66,628,497,744,200,587,309]) (D 749 (C [66,628,749,457,200,587,309]) (C [66,628,497,870,753,587,309])))),
  (27131956732002, (D 596 (D 721 (D 619 (D 744 (C [124,497,744,200,587,309,619]) (C [124,749,457,200,587,309,619])) (D 744 (C [66,628,497,744,200,587,309]) (C [66,628,749,457,200,587,309]))) (D 619 (D 744 (C [124,497,744,200,587,309,619]) (C [124,749,457,200,587,309,619])) (D 744 (C [66,628,497,744,200,587,309]) (C [66,628,749,457,200,587,309])))) (D 721 (C [66,600,721,457,200,587,309]) (D 619 (D 744 (C [124,497,744,200,587,309,619]) (C [124,749,457,200,587,309,619])) (D 744 (C [66,628,497,744,200,587,309]) (C [66,628,749,457,200,587,309])))))),
  (29330979987554, (D 619 (C [124,749,457,200,587,309,619]) (D 624 (C [124,749,457,200,587,624,871]) (C [66,628,749,457,200,587,309])))),
  (26032278380642, (D 575 (C [185,621,364,1003,746,202,575]) (D 580 (C [185,621,364,1003,746,580,442]) (C [621,364,1003,746,202,323,584])))),
  (26032345489506, (D 575 (D 746 (C [454,575,185,621,364,1003,746]) (C [81,454,575,185,621,364,751])) (D 746 (C [580,442,185,621,364,1003,746]) (C [81,580,442,185,621,364,751])))),
  (28231368745058, (D 575 (D 621 (C [81,454,575,185,621,364,751]) (C [81,454,575,626,243,364,751])) (D 621 (C [81,580,442,185,621,364,751]) (C [81,580,442,626,243,364,751])))),
  (26032412598370, (D 742 (C [81,580,442,185,621,742,324]) (D 746 (C [580,442,185,621,364,1003,746]) (C [81,580,442,185,621,364,751])))),
  (28231435853922, (D 603 (D 728 (D 621 (D 742 (C [81,580,442,185,621,742,324]) (C [81,580,442,185,621,364,751])) (D 742 (C [81,580,442,626,243,742,324]) (C [81,580,442,626,243,364,751]))) (D 621 (D 742 (C [81,580,442,185,621,742,324]) (C [81,580,442,185,621,364,751])) (D 742 (C [81,580,442,626,243,742,324]) (C [81,580,442,626,243,364,751])))) (D 728 (C [81,580,442,185,607,728,324]) (D 621 (D 742 (C [81,580,442,185,621,742,324]) (C [81,580,442,185,621,364,751])) (D 742 (C [81,580,442,626,243,742,324]) (C [81,580,442,626,243,364,751])))))),
  (30430459109474, (D 617 (C [81,580,617,1004,243,742,324]) (D 621 (C [81,580,442,185,621,742,324]) (C [81,580,442,626,243,742,324])))),
  (27131893817442, (D 578 (C [124,497,744,578,188,309,619]) (D 582 (C [124,497,744,200,335,582,619]) (C [124,497,744,200,587,309,619])))),
  (27131960926306, (D 578 (D 744 (C [124,497,744,578,188,309,619]) (C [124,749,457,578,188,309,619])) (D 744 (C [124,497,744,200,587,309,619]) (C [124,749,457,200,587,309,619])))),
  (29330984181858, (D 578 (D 619 (C [124,749,457,578,188,309,619]) (C [124,749,457,578,188,624,871])) (D 619 (C [124,749,457,200,587,309,619]) (C [124,749,457,200,587,624,871])))),
  (27201787699298, (D 996 (C [124,497,996,606,188,309,619]) (D 1001 (C [124,1001,863,606,188,309,619]) (C [188,309,619,1006,350,863,606])))),
  (29400810954850, (D 440 (D 619 (D 1001 (C [124,1001,863,606,188,309,619]) (C [188,309,619,1006,350,863,606])) (D 1001 (C [124,1001,863,606,188,624,745]) (C [188,624,745,1006,350,863,606]))) (D 98 (D 481 (C [98,863,606,188,309,444,481]) (D 619 (D 1001 (C [485,606,188,309,619,124,1001]) (C [98,485,606,188,309,619,1006])) (D 1001 (C [485,606,188,624,745,124,1001]) (C [98,485,606,188,624,745,1006])))) (C [84,107,606,188,309,444,467])))),
  (28231372939362, (D 575 (C [626,243,364,751,81,454,575]) (D 580 (C [442,626,243,364,751,81,580]) (C [69,442,626,243,364,751,585]))))
]

private theorem pass78 : block78.all approved = true := by decide +kernel

private def block79 : List (Nat × Cert) := [
  (28231440048226, (D 580 (D 742 (C [442,626,243,742,324,81,580]) (C [442,626,243,364,751,81,580])) (D 742 (C [69,442,626,243,742,324,585]) (C [69,442,626,243,364,751,585])))),
  (30430463303778, (D 580 (D 617 (C [617,1004,243,742,324,81,580]) (C [442,626,243,742,324,81,580])) (D 617 (C [69,617,1004,243,742,324,585]) (C [69,442,626,243,742,324,585])))),
  (28266940637282, (D 994 (C [69,442,626,243,994,730,613]) (D 999 (C [69,442,626,999,483,730,613]) (C [69,442,626,243,364,1003,613])))),
  (30465963892834, (D 311 (D 226 (C [69,442,311,334,203,226,613]) (D 352 (D 617 (D 994 (C [69,617,878,243,994,352,613]) (C [69,617,878,999,231,352,613])) (D 994 (C [69,442,626,243,994,352,613]) (C [69,442,626,999,231,352,613]))) (C [69,442,311,362,231,730,613]))) (D 617 (D 994 (C [69,617,878,243,994,730,613]) (C [69,617,878,999,483,730,613])) (D 994 (C [69,442,626,243,994,730,613]) (C [69,442,626,999,483,730,613]))))),
  (29330986279010, (D 578 (C [440,624,871,124,749,457,578]) (D 583 (C [67,440,624,871,124,749,583]) (C [624,871,124,749,457,200,587])))),
  (29400813052002, (D 184 (D 367 (C [67,440,624,367,334,203,184]) (D 241 (D 606 (D 1001 (C [440,624,241,124,1001,863,606]) (C [440,624,241,1006,350,863,606])) (D 1001 (C [67,440,624,241,124,1001,611]) (C [67,440,624,241,1006,350,611]))) (C [67,440,624,745,124,245,184]))) (D 606 (D 1001 (C [188,624,745,124,1001,863,606]) (C [188,624,745,1006,350,863,606])) (D 1001 (C [67,188,624,745,124,1001,611]) (C [67,188,624,745,1006,350,611]))))),
  (29469532528738, (D 997 (C [67,440,624,997,229,350,611]) (D 1001 (C [67,440,624,745,124,1001,611]) (C [67,440,624,745,1006,350,611])))),
  (30430465400930, (D 576 (C [186,321,617,1004,243,742,576]) (D 580 (C [81,580,617,1004,243,742,324]) (C [321,617,1004,243,742,324,585])))),
  (30465965989986, (D 65 (D 495 (D 112 (C [65,186,321,617,878,243,112]) (D 604 (D 994 (C [186,321,617,122,243,994,604]) (C [186,321,617,122,999,483,604])) (D 994 (C [321,617,122,243,994,730,613]) (C [321,617,122,999,483,730,613])))) (C [65,186,321,617,500,467,84])) (D 604 (D 994 (C [69,617,878,243,994,604,186]) (C [69,617,878,999,483,604,186])) (D 994 (C [69,617,878,243,994,730,613]) (C [69,617,878,999,483,730,613]))))),
  (30534685466722, (D 994 (C [604,186,321,617,878,243,994]) (D 999 (C [483,604,186,321,617,878,999]) (C [110,483,604,186,321,617,1004])))),
  (24927329884322, (D 591 (C [628,245,744,879,97,470,591]) (D 596 (C [66,628,245,744,879,97,596]) (C [66,628,245,744,879,601,309])))),
  (24929477367970, (D 596 (D 870 (D 214 (C [66,628,245,870,214,349,596]) (D 718 (C [66,628,245,870,718,349,596]) (C [37,333,727,218,171,481,98]))) (C [66,628,245,744,879,349,596])) (D 870 (D 214 (C [66,628,245,870,214,601,309]) (D 718 (C [66,628,245,870,718,601,309]) (C [37,333,727,218,171,481,98]))) (C [66,628,245,744,879,601,309])))),
  (27128500623522, (D 619 (D 596 (D 214 (C [124,497,870,214,349,596,619]) (D 718 (C [124,497,870,718,349,596,619]) (C [37,333,727,218,171,481,98]))) (D 214 (C [124,497,870,214,601,309,619]) (D 718 (C [124,497,870,718,601,309,619]) (C [37,333,727,218,171,481,98])))) (D 596 (D 214 (C [66,628,497,870,214,349,596]) (D 718 (C [66,628,497,870,718,349,596]) (C [37,333,727,218,171,481,98]))) (D 214 (C [66,628,497,870,214,601,309]) (D 718 (C [66,628,497,870,718,601,309]) (C [37,333,727,218,171,481,98])))))),
  (24931624851618, (D 870 (C [66,628,245,870,214,601,309]) (D 875 (C [66,628,875,471,214,601,309]) (C [66,628,245,744,879,601,309])))),
  (27130648107170, (D 619 (D 870 (C [124,497,870,214,601,309,619]) (C [124,875,471,214,601,309,619])) (D 870 (C [66,628,497,870,214,601,309]) (C [66,628,875,471,214,601,309])))),
  (29329671362722, (D 619 (C [124,875,471,214,601,309,619]) (D 624 (C [124,875,471,214,601,624,745]) (C [66,628,875,471,214,601,309]))))
]

private theorem pass79 : block79.all approved = true := by decide +kernel

private def block80 : List (Nat × Cert) := [
  (24932799256738, (D 577 (C [628,245,870,753,83,456,577]) (D 582 (C [66,628,245,870,753,83,582]) (C [66,628,245,870,753,587,309])))),
  (24932866365602, (D 582 (D 744 (C [66,628,245,744,725,335,582]) (C [66,628,245,870,753,335,582])) (D 744 (C [66,628,245,744,725,587,309]) (C [66,628,245,870,753,587,309])))),
  (27131889621154, (D 582 (D 619 (C [124,497,744,725,335,582,619]) (C [66,628,497,744,725,335,582])) (D 619 (C [124,497,744,725,587,309,619]) (C [66,628,497,744,725,587,309])))),
  (24932933474466, (D 744 (C [66,628,245,744,200,587,309]) (D 749 (C [66,628,749,457,200,587,309]) (C [66,628,245,870,753,587,309])))),
  (27131956730018, (D 596 (D 619 (D 744 (C [124,497,744,200,587,309,619]) (C [124,749,457,200,587,309,619])) (D 744 (C [66,628,497,744,200,587,309]) (C [66,628,749,457,200,587,309]))) (D 721 (C [66,600,721,457,200,587,309]) (D 619 (D 744 (C [124,497,744,200,587,309,619]) (C [124,749,457,200,587,309,619])) (D 744 (C [66,628,497,744,200,587,309]) (C [66,628,749,457,200,587,309])))))),
  (29330979985570, (D 619 (C [124,749,457,200,587,309,619]) (D 624 (C [124,749,457,200,587,624,871]) (C [66,628,749,457,200,587,309])))),
  (26025768818850, (D 589 (D 580 (D 185 (C [185,621,364,1003,872,216,589]) (C [37,333,580,190,171,481,98])) (C [216,589,584,621,364,1003,872])) (D 594 (D 580 (D 185 (C [442,185,621,364,1003,872,594]) (C [37,333,580,190,171,481,98])) (C [364,1003,872,594,442,584,621])) (C [216,715,598,621,364,1003,872])))),
  (26027916302498, (D 872 (D 112 (D 589 (D 580 (D 185 (C [37,333,580,442,185,621,112]) (C [37,333,580,190,171,481,98])) (C [216,589,584,621,112,1003,872])) (D 580 (D 185 (C [37,333,580,442,185,621,112]) (C [37,333,580,190,171,481,98])) (C [594,442,584,621,112,1003,872]))) (D 589 (D 580 (D 185 (C [185,621,364,121,872,216,589]) (C [37,333,580,190,171,481,98])) (C [216,589,584,621,364,121,872])) (D 185 (C [594,442,185,621,364,121,872]) (C [594,190,171,481,98,121,872])))) (D 112 (D 589 (D 580 (D 185 (C [37,333,580,442,185,621,112]) (C [37,333,580,190,171,481,98])) (C [95,216,589,584,621,112,877])) (D 580 (D 185 (C [37,333,580,442,185,621,112]) (C [37,333,580,190,171,481,98])) (C [95,594,442,584,621,112,877]))) (D 589 (D 580 (D 185 (C [185,621,364,877,95,216,589]) (C [37,333,580,190,171,481,98])) (C [95,216,589,584,621,364,877])) (D 580 (D 185 (C [442,185,621,364,877,95,594]) (C [37,333,580,190,171,481,98])) (C [95,594,442,584,621,364,877])))))),
  (28226939558050, (D 589 (D 621 (D 580 (D 185 (C [185,621,364,877,95,216,589]) (C [37,333,580,190,171,481,98])) (C [95,216,589,584,621,364,877])) (C [95,216,589,626,243,364,877])) (D 621 (D 580 (D 185 (C [442,185,621,364,877,95,594]) (C [37,333,580,190,171,481,98])) (C [95,594,442,584,621,364,877])) (C [95,594,442,626,243,364,877])))),
  (26030063786146, (D 112 (D 338 (D 185 (D 868 (C [95,594,442,185,621,868,338]) (D 872 (C [594,442,185,621,112,1003,872]) (C [95,594,442,185,621,112,877]))) (D 580 (C [37,333,580,190,171,481,98]) (D 868 (C [95,594,190,584,621,868,338]) (D 872 (C [594,190,584,621,112,1003,872]) (C [95,594,190,584,621,112,877]))))) (D 185 (C [37,347,594,442,185,621,112]) (C [37,347,594,190,171,481,98]))) (D 338 (D 185 (D 868 (C [95,594,442,185,621,868,338]) (D 872 (C [594,442,185,621,364,121,872]) (C [95,594,442,185,621,364,877]))) (D 580 (C [37,333,580,190,171,481,98]) (D 868 (C [95,594,190,584,621,868,338]) (D 872 (C [594,190,171,481,98,121,872]) (C [95,594,190,584,621,364,877]))))) (D 185 (D 868 (C [594,442,185,621,868,716,95]) (D 872 (C [594,442,185,621,364,121,872]) (C [594,442,185,621,364,877,95]))) (C [37,347,594,190,171,481,98]))))),
  (28229087041698, (D 338 (D 868 (D 621 (D 185 (C [95,594,442,185,621,868,338]) (D 580 (C [37,333,580,190,171,481,98]) (C [95,594,190,584,621,868,338]))) (C [95,594,442,626,243,868,338])) (D 621 (D 185 (C [95,594,442,185,621,364,877]) (D 580 (C [37,333,580,190,171,481,98]) (C [95,594,190,584,621,364,877]))) (C [95,594,442,626,243,364,877]))) (D 185 (D 603 (D 868 (D 621 (C [594,442,185,621,868,716,95]) (C [594,442,626,243,868,716,95])) (D 621 (C [594,442,185,621,364,877,95]) (C [594,442,626,243,364,877,95]))) (C [37,347,594,442,185,607,98])) (C [37,347,594,190,171,481,98])))),
  (30428110297250, (D 617 (C [95,594,617,1004,243,868,716]) (D 621 (D 185 (C [95,594,442,185,621,868,716]) (D 580 (C [37,333,580,190,171,481,98]) (C [95,594,190,584,621,868,716]))) (C [95,594,442,626,243,868,716])))),
  (26032278378658, (D 575 (C [202,575,598,621,364,1003,746]) (D 580 (C [364,1003,746,580,442,598,621]) (C [202,722,584,621,364,1003,746])))),
  (26032345487522, (D 575 (D 746 (C [202,575,598,621,364,1003,746]) (C [81,202,575,598,621,364,751])) (D 746 (C [580,442,598,621,364,1003,746]) (C [81,580,442,598,621,364,751])))),
  (28231368743074, (D 575 (D 621 (C [81,202,575,598,621,364,751]) (C [81,202,575,626,243,364,751])) (D 621 (C [81,580,442,598,621,364,751]) (C [81,580,442,626,243,364,751])))),
  (26032412596386, (D 742 (C [81,580,442,598,621,742,723]) (D 746 (C [580,442,598,621,364,1003,746]) (C [81,580,442,598,621,364,751]))))
]

private theorem pass80 : block80.all approved = true := by decide +kernel

private def block81 : List (Nat × Cert) := [
  (28231435851938, (D 185 (D 324 (D 603 (D 621 (D 742 (C [81,580,442,185,621,742,324]) (C [81,580,442,185,621,364,751])) (D 742 (C [81,580,442,626,243,742,324]) (C [81,580,442,626,243,364,751]))) (D 728 (C [81,580,442,185,607,728,324]) (D 621 (D 742 (C [81,580,442,185,621,742,324]) (C [81,580,442,185,621,364,751])) (D 742 (C [81,580,442,626,243,742,324]) (C [81,580,442,626,243,364,751]))))) (D 603 (D 621 (D 742 (C [580,442,185,621,742,723,81]) (C [580,442,185,621,364,751,81])) (D 742 (C [580,442,626,243,742,723,81]) (C [580,442,626,243,364,751,81]))) (C [37,333,580,442,185,607,98]))) (D 324 (D 728 (C [81,580,190,171,481,728,324]) (D 603 (D 621 (D 742 (C [81,580,190,598,621,742,324]) (C [81,580,190,598,621,364,751])) (D 742 (C [81,580,190,626,243,742,324]) (C [81,580,190,626,243,364,751]))) (D 621 (D 742 (C [81,580,190,598,621,742,324]) (C [81,580,190,598,621,364,751])) (D 742 (C [81,580,190,626,243,742,324]) (C [81,580,190,626,243,364,751]))))) (C [37,333,580,190,171,481,98])))),
  (30430459107490, (D 617 (C [81,580,617,1004,243,742,723]) (D 621 (C [81,580,442,598,621,742,723]) (C [81,580,442,626,243,742,723])))),
  (27128569829538, (D 718 (C [124,497,870,718,202,575,745]) (D 722 (D 214 (C [124,497,870,214,349,722,745]) (D 592 (C [124,497,870,592,349,722,745]) (C [37,319,601,218,171,481,98]))) (D 214 (C [124,497,870,214,727,575,745]) (D 592 (C [124,497,870,592,727,575,745]) (C [37,319,601,218,171,481,98])))))),
  (27130717313186, (D 718 (D 870 (C [124,497,870,718,202,575,745]) (C [124,875,471,718,202,575,745])) (D 870 (C [124,497,870,214,727,575,745]) (C [124,875,471,214,727,575,745])))),
  (29329740568738, (D 718 (D 745 (C [124,875,471,718,202,575,745]) (C [124,875,471,718,202,750,619])) (D 745 (C [124,875,471,214,727,575,745]) (C [124,875,471,214,727,750,619])))),
  (27201584273570, (D 996 (C [124,497,996,732,202,575,745]) (D 1001 (C [124,1001,863,732,202,575,745]) (C [202,575,745,1006,350,863,732])))),
  (29400607529122, (D 98 (D 745 (D 1001 (C [863,732,202,575,745,124,1001]) (C [98,863,732,202,575,745,1006])) (D 1001 (C [863,732,202,750,619,124,1001]) (C [98,863,732,202,750,619,1006]))) (D 454 (D 745 (D 1001 (C [107,732,202,575,745,124,1001]) (C [107,732,202,575,745,1006,350])) (D 1001 (C [107,732,202,750,619,124,1001]) (C [107,732,202,750,619,1006,350]))) (C [84,107,732,202,575,458,467])))),
  (28227041269922, (D 715 (C [752,243,364,877,95,216,715]) (D 720 (C [456,752,243,364,877,95,720]) (C [83,456,752,243,364,877,725])))),
  (28229188753570, (D 720 (D 868 (C [456,752,243,868,590,95,720]) (C [456,752,243,364,877,95,720])) (D 868 (C [83,456,752,243,868,590,725]) (C [83,456,752,243,364,877,725])))),
  (30428212009122, (D 720 (D 743 (C [743,1004,243,868,590,95,720]) (C [456,752,243,868,590,95,720])) (D 743 (C [83,743,1004,243,868,590,725]) (C [83,456,752,243,868,590,725])))),
  (28266769717410, (D 994 (C [83,456,752,243,994,604,739]) (D 999 (C [83,456,752,999,231,604,739]) (C [83,456,752,243,364,1003,739])))),
  (30465792972962, (D 743 (D 994 (C [83,743,878,243,994,604,739]) (C [83,743,878,999,231,604,739])) (D 994 (C [83,456,752,243,994,604,739]) (C [83,456,752,999,231,604,739])))),
  (29329807677602, (D 718 (C [202,750,619,124,875,471,718]) (D 723 (C [81,202,750,619,124,875,723]) (C [750,619,124,875,471,214,727])))),
  (29400674637986, (D 732 (D 1001 (C [202,750,619,124,1001,863,732]) (C [202,750,619,1006,350,863,732])) (D 1001 (C [81,202,750,619,124,1001,737]) (C [81,202,750,619,1006,350,737])))),
  (29469394114722, (D 997 (C [81,202,750,997,229,350,737]) (D 1001 (C [81,202,750,619,124,1001,737]) (C [81,202,750,619,1006,350,737])))),
  (30428279117986, (D 716 (D 200 (C [200,335,743,1004,243,868,716]) (D 578 (C [243,868,716,578,335,743,1004]) (C [37,319,587,204,171,481,98]))) (D 720 (C [95,720,743,1004,243,868,590]) (C [243,868,590,725,335,743,1004]))))
]

private theorem pass81 : block81.all approved = true := by decide +kernel

private def block82 : List (Nat × Cert) := [
  (30465860081826, (D 495 (D 994 (D 730 (D 200 (C [994,730,200,335,743,878,243]) (D 578 (C [171,495,994,730,578,335,204]) (C [37,319,587,204,171,467,84]))) (C [994,604,739,335,743,878,243])) (D 730 (D 200 (C [200,335,743,878,999,231,730]) (D 578 (C [231,730,578,335,743,878,999]) (C [37,319,587,204,171,467,84]))) (C [231,604,739,335,743,878,999]))) (D 578 (D 79 (C [79,578,335,743,500,467,84]) (D 994 (D 730 (C [83,743,500,243,994,730,578]) (C [83,743,500,243,994,604,739])) (D 730 (C [83,743,500,999,231,730,578]) (C [83,743,500,999,231,604,739])))) (C [37,319,587,743,500,467,84])))),
  (30534579558562, (D 495 (D 861 (D 112 (D 578 (D 994 (C [730,578,335,743,878,243,994]) (D 999 (C [483,730,578,335,743,878,999]) (C [110,483,730,578,335,743,1004]))) (C [37,319,587,743,878,243,112])) (D 200 (D 994 (C [730,200,335,743,122,243,994]) (D 999 (C [483,730,200,335,743,122,999]) (C [110,483,730,200,335,743,1004]))) (D 578 (C [730,578,335,204,171,467,861]) (C [37,319,587,204,171,467,84])))) (D 112 (D 578 (D 994 (C [730,578,335,743,878,243,994]) (D 999 (C [483,730,578,335,743,878,999]) (C [110,483,730,578,335,743,1004]))) (C [37,319,587,743,878,243,112])) (D 200 (D 994 (C [730,200,335,743,122,243,994]) (D 999 (C [483,730,200,335,743,122,999]) (C [110,483,730,200,335,743,1004]))) (D 578 (D 994 (C [730,578,335,204,171,495,994]) (D 999 (C [483,730,578,335,743,122,999]) (C [110,483,730,578,335,743,1004]))) (C [37,319,587,204,171,467,84]))))) (D 578 (D 994 (C [730,578,335,743,500,243,994]) (D 999 (C [483,730,578,335,743,500,999]) (C [110,483,730,578,335,743,1004]))) (C [37,319,587,743,500,467,84])))),
  (27131893815458, (D 578 (C [124,497,744,578,188,596,619]) (D 582 (C [124,497,744,725,335,582,619]) (C [124,497,744,725,587,596,619])))),
  (27131960924322, (D 578 (D 744 (C [124,497,744,578,188,596,619]) (C [124,749,457,578,188,596,619])) (D 744 (C [124,497,744,200,587,596,619]) (C [124,749,457,200,587,596,619])))),
  (29330984179874, (D 578 (D 619 (C [124,749,457,578,188,596,619]) (C [124,749,457,578,188,624,871])) (D 619 (C [124,749,457,200,587,596,619]) (C [124,749,457,200,587,624,871])))),
  (27201787697314, (D 996 (C [124,497,996,606,188,582,619]) (D 1001 (C [124,1001,863,606,188,582,619]) (C [188,582,619,1006,350,863,606])))),
  (29400810952866, (D 98 (D 619 (D 1001 (C [863,606,188,582,619,124,1001]) (C [98,863,606,188,582,619,1006])) (D 1001 (C [863,606,188,624,745,124,1001]) (C [98,863,606,188,624,745,1006]))) (D 440 (D 619 (D 1001 (C [107,606,188,582,619,124,1001]) (C [107,606,188,582,619,1006,350])) (D 1001 (C [107,606,188,624,745,124,1001]) (C [107,606,188,624,745,1006,350]))) (C [84,107,606,188,582,444,467])))),
  (28231372937378, (D 575 (C [626,243,364,751,81,202,575]) (D 580 (C [442,626,243,364,751,81,580]) (C [69,442,626,243,364,751,585])))),
  (28231440046242, (D 580 (D 742 (C [442,626,243,742,723,81,580]) (C [442,626,243,364,751,81,580])) (D 742 (C [69,442,626,243,742,723,585]) (C [69,442,626,243,364,751,585])))),
  (30430463301794, (D 580 (D 617 (C [617,1004,243,742,723,81,580]) (C [442,626,243,742,723,81,580])) (D 617 (C [69,617,1004,243,742,723,585]) (C [69,442,626,243,742,723,585])))),
  (28266940635298, (D 994 (C [69,442,626,243,994,730,613]) (D 999 (C [69,442,626,999,231,730,613]) (C [69,442,626,243,364,1003,613])))),
  (30465963890850, (D 617 (D 994 (C [69,617,878,243,994,730,613]) (C [69,617,878,999,231,730,613])) (D 994 (C [69,442,626,243,994,730,613]) (C [69,442,626,999,231,730,613])))),
  (29330986277026, (D 578 (C [188,624,871,124,749,457,578]) (D 583 (C [67,188,624,871,124,749,583]) (C [624,871,124,749,457,200,587])))),
  (29400813050018, (D 606 (D 1001 (C [188,624,745,124,1001,863,606]) (C [188,624,745,1006,350,863,606])) (D 1001 (C [67,188,624,745,124,1001,611]) (C [67,188,624,745,1006,350,611])))),
  (29469532526754, (D 997 (C [67,188,624,997,229,350,611]) (D 1001 (C [67,188,624,745,124,1001,611]) (C [67,188,624,745,1006,350,611])))),
  (30430465398946, (D 576 (C [243,742,576,599,321,617,1004]) (D 580 (C [81,580,617,1004,243,742,723]) (C [243,742,723,585,321,617,1004]))))
]

private theorem pass82 : block82.all approved = true := by decide +kernel

private def block83 : List (Nat × Cert) := [
  (30465965988002, (D 495 (D 604 (D 994 (C [994,604,585,321,617,878,243]) (C [231,604,585,321,617,878,999])) (D 994 (C [994,730,613,321,617,878,243]) (C [231,730,613,321,617,878,999]))) (D 65 (C [65,585,321,617,500,467,84]) (D 604 (D 994 (C [69,617,500,243,994,604,585]) (C [69,617,500,999,231,604,585])) (D 994 (C [69,617,500,243,994,730,613]) (C [69,617,500,999,231,730,613])))))),
  (30534685464738, (D 994 (C [604,585,321,617,878,243,994]) (D 999 (C [483,604,585,321,617,878,999]) (C [110,483,604,585,321,617,1004])))),
  (24932799258786, (D 577 (C [628,245,870,753,83,456,577]) (D 582 (C [66,628,245,870,753,83,582]) (C [66,628,245,870,753,587,309])))),
  (24932866367650, (D 582 (D 744 (C [66,628,245,744,725,335,582]) (C [66,628,245,870,753,335,582])) (D 744 (C [66,628,245,744,725,587,309]) (C [66,628,245,870,753,587,309])))),
  (27131889623202, (D 582 (D 619 (C [124,497,744,725,335,582,619]) (C [66,628,497,744,725,335,582])) (D 619 (C [124,497,744,725,587,309,619]) (C [66,628,497,744,725,587,309])))),
  (24932933476514, (D 744 (C [66,628,245,744,200,587,309]) (D 749 (C [66,628,749,457,200,587,309]) (C [66,628,245,870,753,587,309])))),
  (27131956732066, (D 721 (D 596 (D 619 (D 744 (C [124,497,744,200,587,309,619]) (C [124,749,457,200,587,309,619])) (D 744 (C [66,628,497,744,200,587,309]) (C [66,628,749,457,200,587,309]))) (C [66,600,721,457,200,587,309])) (D 596 (D 619 (D 744 (C [124,497,744,200,587,309,619]) (C [124,749,457,200,587,309,619])) (D 744 (C [66,628,497,744,200,587,309]) (C [66,628,749,457,200,587,309]))) (D 619 (D 744 (C [124,497,744,200,587,309,619]) (C [124,749,457,200,587,309,619])) (D 744 (C [66,628,497,744,200,587,309]) (C [66,628,749,457,200,587,309])))))),
  (29330979987618, (D 619 (C [124,749,457,200,587,309,619]) (D 624 (C [124,749,457,200,587,624,871]) (C [66,628,749,457,200,587,309])))),
  (26032278380706, (D 575 (C [202,575,598,621,364,1003,746]) (D 580 (C [364,1003,746,580,442,598,621]) (C [202,323,584,621,364,1003,746])))),
  (26032345489570, (D 575 (D 746 (C [202,575,598,621,364,1003,746]) (C [81,202,575,598,621,364,751])) (D 746 (C [580,442,598,621,364,1003,746]) (C [81,580,442,598,621,364,751])))),
  (28231368745122, (D 575 (D 621 (C [81,202,575,598,621,364,751]) (C [81,202,575,626,243,364,751])) (D 621 (C [81,580,442,598,621,364,751]) (C [81,580,442,626,243,364,751])))),
  (26032412598434, (D 742 (C [81,580,442,598,621,742,324]) (D 746 (C [580,442,598,621,364,1003,746]) (C [81,580,442,598,621,364,751])))),
  (28231435853986, (D 728 (D 185 (D 603 (D 742 (D 621 (C [81,580,442,185,621,742,324]) (C [81,580,442,626,243,742,324])) (D 621 (C [81,580,442,185,621,364,751]) (C [81,580,442,626,243,364,751]))) (C [81,580,442,185,607,728,324])) (C [81,580,190,171,481,728,324])) (D 742 (D 621 (C [81,580,442,598,621,742,324]) (C [81,580,442,626,243,742,324])) (D 621 (C [81,580,442,598,621,364,751]) (C [81,580,442,626,243,364,751]))))),
  (30430459109538, (D 617 (C [81,580,617,1004,243,742,324]) (D 621 (C [81,580,442,598,621,742,324]) (C [81,580,442,626,243,742,324])))),
  (27131893817506, (D 578 (C [124,497,744,578,188,309,619]) (D 582 (C [124,497,744,725,335,582,619]) (C [124,497,744,725,587,309,619])))),
  (27131960926370, (D 578 (D 744 (C [124,497,744,578,188,309,619]) (C [124,749,457,578,188,309,619])) (D 744 (C [124,497,744,200,587,309,619]) (C [124,749,457,200,587,309,619]))))
]

private theorem pass83 : block83.all approved = true := by decide +kernel

private def block84 : List (Nat × Cert) := [
  (29330984181922, (D 578 (D 619 (C [124,749,457,578,188,309,619]) (C [124,749,457,578,188,624,871])) (D 619 (C [124,749,457,200,587,309,619]) (C [124,749,457,200,587,624,871])))),
  (27201787699362, (D 996 (C [124,497,996,606,188,309,619]) (D 1001 (C [124,1001,863,606,188,309,619]) (C [188,309,619,1006,350,863,606])))),
  (29400810954914, (D 440 (D 619 (D 1001 (C [124,1001,863,606,188,309,619]) (C [188,309,619,1006,350,863,606])) (D 1001 (C [124,1001,863,606,188,624,745]) (C [188,624,745,1006,350,863,606]))) (D 98 (D 481 (C [98,863,606,188,309,444,481]) (D 619 (D 1001 (C [485,606,188,309,619,124,1001]) (C [98,485,606,188,309,619,1006])) (D 1001 (C [485,606,188,624,745,124,1001]) (C [98,485,606,188,624,745,1006])))) (C [84,107,606,188,309,444,467])))),
  (28231372939426, (D 575 (C [626,243,364,751,81,202,575]) (D 580 (C [442,626,243,364,751,81,580]) (C [69,442,626,243,364,751,585])))),
  (28231440048290, (D 580 (D 742 (C [442,626,243,742,324,81,580]) (C [442,626,243,364,751,81,580])) (D 742 (C [69,442,626,243,742,324,585]) (C [69,442,626,243,364,751,585])))),
  (30430463303842, (D 580 (D 617 (C [617,1004,243,742,324,81,580]) (C [442,626,243,742,324,81,580])) (D 617 (C [69,617,1004,243,742,324,585]) (C [69,442,626,243,742,324,585])))),
  (28266940637346, (D 994 (C [69,442,626,243,994,730,613]) (D 999 (C [69,442,626,999,231,730,613]) (C [69,442,626,243,364,1003,613])))),
  (30465963892898, (D 311 (D 352 (D 617 (D 994 (C [69,617,878,243,994,352,613]) (C [69,617,878,999,231,352,613])) (D 994 (C [69,442,626,243,994,352,613]) (C [69,442,626,999,231,352,613]))) (C [69,442,311,362,231,730,613])) (D 352 (D 617 (D 994 (C [69,617,878,243,994,352,613]) (C [69,617,878,999,231,352,613])) (D 994 (C [69,442,626,243,994,352,613]) (C [69,442,626,999,231,352,613]))) (D 617 (D 994 (C [69,617,878,243,994,730,613]) (C [69,617,878,999,231,730,613])) (D 994 (C [69,442,626,243,994,730,613]) (C [69,442,626,999,231,730,613])))))),
  (29330986279074, (D 578 (C [188,624,871,124,749,457,578]) (D 583 (C [67,188,624,871,124,749,583]) (C [624,871,124,749,457,200,587])))),
  (29400813052066, (D 606 (D 1001 (C [188,624,745,124,1001,863,606]) (C [188,624,745,1006,350,863,606])) (D 1001 (C [67,188,624,745,124,1001,611]) (C [67,188,624,745,1006,350,611])))),
  (29469532528802, (D 997 (C [67,188,624,997,229,350,611]) (D 1001 (C [67,188,624,745,124,1001,611]) (C [67,188,624,745,1006,350,611])))),
  (30430465400994, (D 576 (C [243,742,576,599,321,617,1004]) (D 580 (C [81,580,617,1004,243,742,324]) (C [243,742,324,585,321,617,1004])))),
  (30465965990050, (D 495 (D 604 (D 994 (C [994,604,585,321,617,878,243]) (C [231,604,585,321,617,878,999])) (D 994 (C [994,730,613,321,617,878,243]) (C [231,730,613,321,617,878,999]))) (D 65 (C [65,585,321,617,500,467,84]) (D 604 (D 994 (C [69,617,500,243,994,604,585]) (C [69,617,500,999,231,604,585])) (D 994 (C [69,617,500,243,994,730,613]) (C [69,617,500,999,231,730,613])))))),
  (30534685466786, (D 994 (C [604,585,321,617,878,243,994]) (D 999 (C [483,604,585,321,617,878,999]) (C [110,483,604,585,321,617,1004])))),
  (24893003668611, (D 591 (C [223,722,591,628,371,996,879]) (D 596 (D 577 (C [223,596,577,628,371,996,879]) (D 183 (C [30,326,587,183,178,488,105]) (C [192,628,371,996,879,223,596]))) (D 577 (C [371,996,879,601,435,577,628]) (D 183 (C [30,326,587,183,178,488,105]) (C [435,192,628,371,996,879,601])))))),
  (24895151152259, (D 870 (D 114 (D 596 (D 577 (C [88,223,596,577,628,371,870]) (D 183 (C [30,326,587,183,178,488,105]) (C [192,628,371,870,88,223,596]))) (D 577 (C [88,601,435,577,628,371,870]) (D 183 (C [30,326,587,183,178,488,105]) (C [435,192,628,371,870,88,601])))) (D 596 (D 577 (C [88,223,596,577,628,119,870]) (D 183 (C [30,326,587,183,178,488,105]) (C [30,326,587,435,192,628,119]))) (D 577 (C [88,601,435,577,628,119,870]) (D 183 (C [30,326,587,183,178,488,105]) (C [30,326,587,435,192,628,119]))))) (D 114 (D 596 (D 577 (C [223,596,577,628,371,114,879]) (D 183 (C [30,326,587,183,178,488,105]) (C [192,628,371,114,879,223,596]))) (D 183 (C [601,183,178,488,105,114,879]) (C [601,435,192,628,371,114,879]))) (D 596 (D 577 (C [223,596,577,628,119,996,879]) (D 183 (C [30,326,587,183,178,488,105]) (C [30,326,587,435,192,628,119]))) (D 577 (C [601,435,577,628,119,996,879]) (D 183 (C [30,326,587,183,178,488,105]) (C [30,326,587,435,192,628,119])))))))
]

private theorem pass84 : block84.all approved = true := by decide +kernel

private def block85 : List (Nat × Cert) := [
  (27094174407811, (D 596 (D 619 (C [88,223,596,619,250,371,870]) (D 577 (C [88,223,596,577,628,371,870]) (D 183 (C [30,326,587,183,178,488,105]) (C [192,628,371,870,88,223,596])))) (D 619 (C [88,601,435,619,250,371,870]) (D 577 (C [88,601,435,577,628,371,870]) (D 183 (C [30,326,587,183,178,488,105]) (C [435,192,628,371,870,88,601])))))),
  (24897298635907, (D 114 (D 340 (D 183 (C [30,340,601,183,178,488,105]) (D 870 (C [601,435,192,628,371,870,88]) (D 875 (C [601,435,192,628,875,723,88]) (C [601,435,192,628,371,114,879])))) (D 183 (D 577 (D 870 (C [88,601,183,577,628,371,870]) (D 875 (C [88,601,183,577,628,875,345]) (C [601,183,178,488,105,114,879]))) (C [30,326,587,183,178,488,105])) (D 870 (C [88,601,435,192,628,371,870]) (D 875 (C [88,601,435,192,628,875,345]) (C [601,435,192,628,371,114,879]))))) (D 340 (D 183 (C [30,340,601,183,178,488,105]) (C [30,340,601,435,192,628,119])) (D 183 (D 577 (D 870 (C [88,601,183,577,628,119,870]) (D 875 (C [88,601,183,577,628,875,345]) (C [601,183,577,628,119,996,879]))) (C [30,326,587,183,178,488,105])) (D 870 (C [88,601,435,192,628,119,870]) (D 875 (C [88,601,435,192,628,875,345]) (C [601,435,192,628,119,996,879]))))))),
  (27096321891459, (D 340 (D 183 (C [30,340,601,183,178,488,105]) (D 610 (D 870 (D 619 (C [601,435,619,250,371,870,88]) (C [601,435,192,628,371,870,88])) (D 619 (C [601,435,619,250,875,723,88]) (C [601,435,192,628,875,723,88]))) (C [30,340,601,435,192,614,105]))) (D 870 (D 619 (C [88,601,435,619,250,371,870]) (D 183 (D 577 (C [88,601,183,577,628,371,870]) (C [30,326,587,183,178,488,105])) (C [88,601,435,192,628,371,870]))) (D 619 (C [88,601,435,619,250,875,345]) (D 183 (D 577 (C [88,601,183,577,628,875,345]) (C [30,326,587,183,178,488,105])) (C [88,601,435,192,628,875,345])))))),
  (29295345147011, (D 619 (C [88,601,435,619,250,875,723]) (D 624 (C [88,601,624,997,250,875,723]) (D 183 (D 577 (C [88,601,183,577,628,875,723]) (C [30,326,587,183,178,488,105])) (C [88,601,435,192,628,875,723]))))),
  (24932799224963, (D 577 (C [209,729,577,628,371,870,753]) (D 582 (C [209,582,605,628,371,870,753]) (C [371,870,753,587,435,605,628])))),
  (24932866333827, (D 582 (D 744 (C [74,209,582,605,628,371,744]) (C [209,582,605,628,371,870,753])) (D 744 (C [74,587,435,605,628,371,744]) (C [587,435,605,628,371,870,753])))),
  (27131889589379, (D 582 (D 619 (C [74,209,582,619,250,371,744]) (C [74,209,582,605,628,371,744])) (D 619 (C [74,587,435,619,250,371,744]) (C [74,587,435,605,628,371,744])))),
  (24932933442691, (D 744 (C [74,587,435,605,628,371,744]) (D 749 (C [74,587,435,605,628,749,730]) (C [587,435,605,628,371,870,753])))),
  (27131956698243, (D 183 (D 326 (C [30,326,587,183,178,474,91]) (D 721 (C [74,587,183,178,474,721,331]) (D 596 (D 619 (D 744 (C [74,587,183,619,250,371,744]) (C [74,587,183,619,250,749,331])) (D 744 (C [74,587,183,605,628,371,744]) (C [74,587,183,605,628,749,331]))) (D 619 (D 744 (C [74,587,183,619,250,371,744]) (C [74,587,183,619,250,749,331])) (D 744 (C [74,587,183,605,628,371,744]) (C [74,587,183,605,628,749,331])))))) (D 326 (D 596 (D 619 (D 744 (C [587,435,619,250,371,744,74]) (C [587,435,619,250,749,730,74])) (D 744 (C [587,435,192,628,371,744,74]) (C [587,435,192,628,749,730,74]))) (C [30,326,587,435,192,600,91])) (D 596 (D 619 (D 744 (C [74,587,435,619,250,371,744]) (C [74,587,435,619,250,749,331])) (D 744 (C [74,587,435,192,628,371,744]) (C [74,587,435,192,628,749,331]))) (D 721 (C [74,587,435,192,600,721,331]) (D 619 (D 744 (C [74,587,435,619,250,371,744]) (C [74,587,435,619,250,749,331])) (D 744 (C [74,587,435,192,628,371,744]) (C [74,587,435,192,628,749,331])))))))),
  (29330979953795, (D 619 (C [74,587,435,619,250,749,730]) (D 624 (C [74,587,624,871,250,749,730]) (C [74,587,435,605,628,749,730])))),
  (25991442603139, (D 589 (C [59,621,238,751,872,90,589]) (D 594 (C [59,621,238,751,872,594,316]) (C [621,238,751,872,90,463,598])))),
  (25993590086787, (D 589 (D 872 (C [59,621,238,751,872,342,589]) (D 211 (D 720 (C [30,326,720,211,178,488,105]) (C [59,621,238,877,725,342,589])) (C [59,621,238,877,221,342,589]))) (D 872 (C [59,621,238,751,872,594,316]) (D 211 (D 720 (C [30,326,720,211,178,488,105]) (C [59,621,238,877,725,594,316])) (C [59,621,238,877,221,594,316]))))),
  (28192613342339, (D 621 (D 589 (D 211 (D 720 (C [30,326,720,211,178,488,105]) (C [59,621,490,877,725,342,589])) (C [59,621,490,877,221,342,589])) (D 211 (D 720 (C [30,326,720,211,178,488,105]) (C [59,621,490,877,725,594,316])) (C [59,621,490,877,221,594,316]))) (D 589 (D 211 (D 720 (C [30,326,720,211,178,488,105]) (C [117,490,877,725,342,589,626])) (C [117,490,877,221,342,589,626])) (D 211 (D 720 (C [30,326,720,211,178,488,105]) (C [117,490,877,725,594,316,626])) (C [117,490,877,221,594,316,626]))))),
  (25995737570435, (D 868 (C [59,621,868,464,221,594,316]) (D 872 (C [59,621,238,751,872,594,316]) (C [59,621,238,877,221,594,316])))),
  (28194760825987, (D 621 (D 868 (C [59,621,868,464,221,594,316]) (C [59,621,490,877,221,594,316])) (D 868 (C [117,868,464,221,594,316,626]) (C [117,490,877,221,594,316,626])))),
  (30393784081539, (D 617 (C [117,868,464,221,594,617,752]) (D 621 (C [59,621,868,464,221,594,316]) (C [117,868,464,221,594,316,626]))))
]

private theorem pass85 : block85.all approved = true := by decide +kernel

private def block86 : List (Nat × Cert) := [
  (26032278346883, (D 575 (C [59,621,238,1003,746,76,575]) (D 580 (C [59,621,238,1003,746,580,316]) (C [621,238,1003,746,76,449,584])))),
  (26032345455747, (D 575 (D 746 (C [59,621,238,1003,746,328,575]) (C [59,621,238,751,732,328,575])) (D 746 (C [59,621,238,1003,746,580,316]) (C [59,621,238,751,732,580,316])))),
  (28231368711299, (D 575 (D 621 (C [59,621,490,751,732,328,575]) (C [117,490,751,732,328,575,626])) (D 621 (C [59,621,490,751,732,580,316]) (C [117,490,751,732,580,316,626])))),
  (26032412564611, (D 742 (C [59,621,742,450,207,580,316]) (D 746 (C [59,621,238,1003,746,580,316]) (C [59,621,238,751,207,580,316])))),
  (28231435820163, (D 603 (D 621 (D 742 (C [59,621,742,450,207,580,316]) (C [59,621,490,751,207,580,316])) (D 742 (C [117,742,450,207,580,316,626]) (C [117,490,751,207,580,316,626]))) (D 728 (C [59,607,728,450,207,580,316]) (D 621 (D 742 (C [59,621,742,450,207,580,316]) (C [59,621,490,751,207,580,316])) (D 742 (C [117,742,450,207,580,316,626]) (C [117,490,751,207,580,316,626])))))),
  (30430459075715, (D 617 (C [117,742,450,207,580,617,1004]) (D 621 (C [59,621,742,450,207,580,316]) (C [117,742,450,207,580,316,626])))),
  (27094211107971, (D 718 (C [76,449,745,250,371,870,718]) (D 722 (C [745,250,371,870,88,223,722]) (C [449,745,250,371,870,88,727])))),
  (27096358591619, (D 718 (D 870 (C [76,449,745,250,371,870,718]) (C [76,449,745,250,875,597,718])) (D 870 (C [449,745,250,371,870,88,727]) (C [449,745,250,875,597,88,727])))),
  (29295381847171, (D 718 (D 745 (C [76,449,745,250,875,597,718]) (C [76,750,997,250,875,597,718])) (D 745 (C [449,745,250,875,597,88,727]) (C [750,997,250,875,597,88,727])))),
  (27200511548547, (D 996 (C [76,449,745,250,371,996,732]) (D 1001 (C [76,449,745,250,1001,611,732]) (C [76,449,745,1006,224,611,732])))),
  (29399534804099, (D 745 (D 1001 (C [76,449,745,250,1001,611,732]) (C [76,449,745,1006,224,611,732])) (D 1001 (C [76,750,871,250,1001,611,732]) (C [76,750,871,1006,224,611,732])))),
  (28192682548355, (D 715 (D 211 (D 594 (C [30,312,594,211,178,488,105]) (C [117,490,877,599,342,715,752])) (C [117,490,877,221,342,715,752])) (D 720 (D 211 (D 594 (C [30,312,594,211,178,488,105]) (C [117,490,877,599,720,582,752])) (C [117,490,877,221,720,582,752])) (C [117,490,877,725,209,582,752])))),
  (28194830032003, (D 720 (D 868 (C [117,868,464,221,720,582,752]) (C [117,490,877,221,720,582,752])) (D 868 (C [117,868,464,725,209,582,752]) (C [117,490,877,725,209,582,752])))),
  (30393853287555, (D 720 (D 743 (C [117,868,464,221,720,743,626]) (C [117,868,464,221,720,582,752])) (D 743 (C [117,868,464,725,209,743,626]) (C [117,868,464,725,209,582,752])))),
  (28265696992387, (D 994 (C [117,994,856,739,209,582,752]) (D 999 (C [209,582,752,999,357,856,739]) (C [117,490,1003,739,209,582,752])))),
  (30464720247939, (D 100 (D 451 (C [91,100,739,209,582,451,474]) (D 743 (D 994 (C [100,739,209,743,626,117,994]) (C [100,739,209,743,626,999,357])) (D 994 (C [100,739,209,582,752,117,994]) (C [100,739,209,582,752,999,357])))) (D 743 (D 994 (C [856,739,209,743,626,117,994]) (C [105,856,739,209,743,626,999])) (D 994 (C [856,739,209,582,752,117,994]) (C [105,856,739,209,582,752,999])))))
]

private theorem pass86 : block86.all approved = true := by decide +kernel

private def block87 : List (Nat × Cert) := [
  (29295448956035, (D 718 (C [250,875,597,718,328,750,997]) (D 723 (D 197 (D 580 (C [30,312,580,197,178,488,105]) (C [250,875,723,585,328,750,997])) (C [207,328,750,997,250,875,723])) (C [88,727,750,997,250,875,597])))),
  (29399601912963, (D 493 (D 580 (C [30,312,580,750,493,474,91]) (D 72 (C [72,585,328,750,493,474,91]) (D 1001 (D 732 (C [76,750,493,250,1001,611,732]) (C [76,750,493,250,1001,737,585])) (D 732 (C [76,750,493,1006,224,611,732]) (C [76,750,493,1006,224,737,585]))))) (D 1001 (D 732 (C [1001,611,732,328,750,871,250]) (D 197 (D 580 (C [30,312,580,197,178,474,91]) (C [178,502,1001,737,585,328,197])) (C [1001,737,207,328,750,871,250]))) (D 732 (C [224,611,732,328,750,871,1006]) (D 197 (D 580 (C [30,312,580,197,178,474,91]) (C [224,737,585,328,750,871,1006])) (C [207,328,750,871,1006,224,737])))))),
  (29468321389699, (D 493 (D 580 (C [30,312,580,750,493,474,91]) (D 997 (C [103,476,737,585,328,750,997]) (D 1001 (C [737,585,328,750,493,250,1001]) (C [476,737,585,328,750,493,1006])))) (D 854 (D 115 (D 197 (D 580 (C [30,312,580,197,178,474,91]) (C [737,585,328,197,178,474,854])) (D 997 (C [103,476,737,207,328,750,997]) (D 1001 (C [737,207,328,750,115,250,1001]) (C [476,737,207,328,750,115,1006])))) (D 580 (C [30,312,580,750,871,250,119]) (D 997 (C [103,476,737,585,328,750,997]) (D 1001 (C [737,585,328,750,871,250,1001]) (C [476,737,585,328,750,871,1006]))))) (D 115 (D 197 (D 580 (C [30,312,580,197,178,474,91]) (D 997 (C [103,476,737,585,328,750,997]) (D 1001 (C [737,585,328,197,178,502,1001]) (C [476,737,585,328,750,115,1006])))) (D 997 (C [103,476,737,207,328,750,997]) (D 1001 (C [737,207,328,750,115,250,1001]) (C [476,737,207,328,750,115,1006])))) (D 580 (C [30,312,580,750,871,250,119]) (D 997 (C [103,476,737,585,328,750,997]) (D 1001 (C [737,585,328,750,871,250,1001]) (C [476,737,585,328,750,871,1006])))))))),
  (30393920396419, (D 716 (C [74,209,743,626,117,868,716]) (D 720 (C [743,626,117,868,464,221,720]) (C [209,743,626,117,868,464,725])))),
  (30464787356803, (D 730 (D 994 (C [74,209,743,626,117,994,730]) (C [74,209,743,626,999,357,730])) (D 994 (C [209,743,626,117,994,856,739]) (C [209,743,626,999,357,856,739])))),
  (30533506833539, (D 994 (C [74,209,743,626,117,994,730]) (D 999 (C [74,209,743,626,999,357,730]) (C [74,209,743,1004,236,357,730])))),
  (27131893783683, (D 578 (C [62,435,619,250,371,744,578]) (D 582 (C [619,250,371,744,74,209,582]) (C [435,619,250,371,744,74,587])))),
  (27131960892547, (D 578 (D 744 (C [62,435,619,250,371,744,578]) (C [62,435,619,250,749,730,578])) (D 744 (C [435,619,250,371,744,74,587]) (C [435,619,250,749,730,74,587])))),
  (29330984148099, (D 578 (D 619 (C [62,435,619,250,749,730,578]) (C [62,624,871,250,749,730,578])) (D 619 (C [435,619,250,749,730,74,587]) (C [624,871,250,749,730,74,587])))),
  (27201787665539, (D 996 (C [62,435,619,250,371,996,606]) (D 1001 (C [62,435,619,250,1001,863,606]) (C [62,435,619,1006,224,863,606])))),
  (29400810921091, (D 619 (D 1001 (C [62,435,619,250,1001,863,606]) (C [62,435,619,1006,224,863,606])) (D 1001 (C [62,624,745,250,1001,863,606]) (C [62,624,745,1006,224,863,606])))),
  (28231372905603, (D 575 (C [117,490,751,732,328,575,626]) (D 580 (C [117,490,751,732,580,603,626]) (C [117,490,751,585,195,603,626])))),
  (28231440014467, (D 580 (D 742 (C [117,742,450,207,580,603,626]) (C [117,490,751,207,580,603,626])) (D 742 (C [117,742,450,585,195,603,626]) (C [117,490,751,585,195,603,626])))),
  (30430463270019, (D 580 (D 617 (C [117,742,450,207,580,617,1004]) (C [117,742,450,207,580,603,626])) (D 617 (C [117,742,450,585,195,617,1004]) (C [117,742,450,585,195,603,626])))),
  (28266940603523, (D 994 (C [117,994,730,613,195,589,626]) (D 999 (C [195,589,626,999,357,730,613]) (C [117,490,1003,613,195,589,626])))),
  (30465963859075, (D 100 (D 437 (C [77,100,613,195,589,437,460]) (D 617 (D 994 (C [100,613,195,617,878,117,994]) (C [100,613,195,617,878,999,357])) (D 994 (C [100,613,195,589,626,117,994]) (C [100,613,195,589,626,999,357])))) (D 617 (D 994 (C [730,613,195,617,878,117,994]) (C [105,730,613,195,617,878,999])) (D 994 (C [730,613,195,589,626,117,994]) (C [105,730,613,195,589,626,999])))))
]

private theorem pass87 : block87.all approved = true := by decide +kernel

private def block88 : List (Nat × Cert) := [
  (29330986245251, (D 578 (C [250,749,730,578,314,624,871]) (D 583 (C [250,749,583,606,314,624,871]) (C [74,587,624,871,250,749,730])))),
  (29400813018243, (D 493 (D 58 (C [58,592,314,624,493,460,77]) (D 606 (D 1001 (C [62,624,493,250,1001,863,606]) (C [62,624,493,1006,224,863,606])) (D 1001 (C [62,624,493,250,1001,611,592]) (C [62,624,493,1006,224,611,592])))) (D 606 (D 1001 (C [1001,863,606,314,624,745,250]) (C [224,863,606,314,624,745,1006])) (D 1001 (C [1001,611,592,314,624,745,250]) (C [224,611,592,314,624,745,1006]))))),
  (29469532494979, (D 997 (C [103,476,611,592,314,624,997]) (D 1001 (C [611,592,314,624,745,250,1001]) (C [476,611,592,314,624,745,1006])))),
  (30430465367171, (D 576 (C [60,195,617,1004,117,742,576]) (D 580 (C [617,1004,117,742,450,207,580]) (C [195,617,1004,117,742,450,585])))),
  (30465965956227, (D 604 (D 994 (C [60,195,617,878,117,994,604]) (C [60,195,617,878,999,357,604])) (D 994 (C [195,617,878,117,994,730,613]) (C [195,617,878,999,357,730,613])))),
  (30534685432963, (D 994 (C [60,195,617,878,117,994,604]) (D 999 (C [60,195,617,878,999,357,604]) (C [60,195,617,1004,236,357,604])))),
  (24932799258755, (D 577 (C [209,456,577,628,497,870,753]) (D 582 (C [209,582,605,628,497,870,753]) (C [309,605,628,497,870,753,587])))),
  (24932866367619, (D 582 (D 744 (C [74,209,582,605,628,497,744]) (C [209,582,605,628,497,870,753])) (D 744 (C [74,587,309,605,628,497,744]) (C [587,309,605,628,497,870,753])))),
  (27131889623171, (D 582 (D 619 (C [74,209,582,619,250,497,744]) (C [74,209,582,605,628,497,744])) (D 619 (C [74,587,309,619,250,497,744]) (C [74,587,309,605,628,497,744])))),
  (24932933476483, (D 744 (C [74,587,309,605,628,497,744]) (D 749 (C [74,587,309,605,628,749,457]) (C [587,309,605,628,497,870,753])))),
  (27131956732035, (D 721 (D 183 (C [74,587,183,164,348,721,457]) (D 596 (D 744 (D 619 (C [74,587,309,619,250,497,744]) (C [74,587,309,192,628,497,744])) (D 619 (C [74,587,309,619,250,749,457]) (C [74,587,309,192,628,749,457]))) (C [74,587,309,192,600,721,457]))) (D 744 (D 619 (C [74,587,309,619,250,497,744]) (C [74,587,309,605,628,497,744])) (D 619 (C [74,587,309,619,250,749,457]) (C [74,587,309,605,628,749,457]))))),
  (29330979987587, (D 619 (C [74,587,309,619,250,749,457]) (D 624 (C [74,587,624,871,250,749,457]) (C [74,587,309,605,628,749,457])))),
  (26032278380675, (D 575 (C [59,621,238,1003,746,76,575]) (D 580 (C [59,621,238,1003,746,580,442]) (C [621,238,1003,746,76,323,584])))),
  (26032345489539, (D 575 (D 746 (C [59,621,238,1003,746,454,575]) (C [59,621,238,751,732,454,575])) (D 746 (C [59,621,238,1003,746,580,442]) (C [59,621,238,751,732,580,442])))),
  (28231368745091, (D 575 (D 621 (C [59,621,364,751,732,454,575]) (C [117,364,751,732,454,575,626])) (D 621 (C [59,621,364,751,732,580,442]) (C [117,364,751,732,580,442,626])))),
  (26032412598403, (D 742 (C [59,621,742,324,207,580,442]) (D 746 (C [59,621,238,1003,746,580,442]) (C [59,621,238,751,207,580,442]))))
]

private theorem pass88 : block88.all approved = true := by decide +kernel

private def block89 : List (Nat × Cert) := [
  (28231435853955, (D 728 (D 603 (D 621 (D 742 (C [59,621,742,324,207,580,442]) (C [59,621,364,751,207,580,442])) (D 742 (C [117,742,324,207,580,442,626]) (C [117,364,751,207,580,442,626]))) (C [59,607,728,324,207,580,442])) (D 603 (D 621 (D 742 (C [59,621,742,324,207,580,442]) (C [59,621,364,751,207,580,442])) (D 742 (C [117,742,324,207,580,442,626]) (C [117,364,751,207,580,442,626]))) (D 621 (D 742 (C [59,621,742,324,207,580,442]) (C [59,621,364,751,207,580,442])) (D 742 (C [117,742,324,207,580,442,626]) (C [117,364,751,207,580,442,626])))))),
  (30430459109507, (D 617 (C [117,742,324,207,580,617,1004]) (D 621 (C [59,621,742,324,207,580,442]) (C [117,742,324,207,580,442,626])))),
  (27131893817475, (D 578 (C [62,309,619,250,497,744,578]) (D 582 (C [619,250,497,744,74,209,582]) (C [309,619,250,497,744,74,587])))),
  (27131960926339, (D 578 (D 744 (C [62,309,619,250,497,744,578]) (C [62,309,619,250,749,457,578])) (D 744 (C [309,619,250,497,744,74,587]) (C [309,619,250,749,457,74,587])))),
  (29330984181891, (D 578 (D 619 (C [62,309,619,250,749,457,578]) (C [62,624,871,250,749,457,578])) (D 619 (C [309,619,250,749,457,74,587]) (C [624,871,250,749,457,74,587])))),
  (27201787699331, (D 996 (C [62,309,619,250,497,996,606]) (D 1001 (C [62,309,619,250,1001,863,606]) (C [62,309,619,1006,224,863,606])))),
  (29400810954883, (D 440 (D 481 (D 619 (D 1001 (C [62,309,619,250,1001,863,606]) (C [62,309,619,1006,224,863,606])) (D 1001 (C [62,624,745,250,1001,863,606]) (C [62,624,745,1006,224,863,606]))) (D 619 (D 1001 (C [62,309,619,250,1001,485,606]) (C [62,309,619,1006,224,485,606])) (D 1001 (C [62,624,745,250,1001,485,606]) (C [62,624,745,1006,224,485,606])))) (D 481 (C [62,309,444,481,224,863,606]) (D 619 (D 1001 (C [62,309,619,250,1001,485,606]) (C [62,309,619,1006,224,485,606])) (D 1001 (C [62,624,745,250,1001,485,606]) (C [62,624,745,1006,224,485,606])))))),
  (28231372939395, (D 575 (C [117,364,751,732,454,575,626]) (D 580 (C [117,364,751,732,580,442,626]) (C [117,364,751,585,195,442,626])))),
  (28231440048259, (D 580 (D 742 (C [117,742,324,207,580,442,626]) (C [117,364,751,207,580,442,626])) (D 742 (C [117,742,324,585,195,442,626]) (C [117,364,751,585,195,442,626])))),
  (30430463303811, (D 580 (D 617 (C [117,742,324,207,580,617,1004]) (C [117,742,324,207,580,442,626])) (D 617 (C [117,742,324,585,195,617,1004]) (C [117,742,324,585,195,442,626])))),
  (28266940637315, (D 994 (C [117,994,730,613,195,442,626]) (D 999 (C [195,442,626,999,483,730,613]) (C [117,364,1003,613,195,442,626])))),
  (30465963892867, (D 311 (D 100 (C [77,100,613,195,442,311,334]) (D 352 (D 617 (D 994 (C [352,613,195,617,878,117,994]) (C [105,352,613,195,617,878,999])) (D 994 (C [352,613,195,442,626,117,994]) (C [105,352,613,195,442,626,999]))) (C [105,730,613,195,442,311,362]))) (D 617 (D 994 (C [117,994,730,613,195,617,878]) (C [195,617,878,999,483,730,613])) (D 994 (C [117,994,730,613,195,442,626]) (C [195,442,626,999,483,730,613]))))),
  (29330986279043, (D 578 (C [250,749,457,578,440,624,871]) (D 583 (C [250,749,583,606,440,624,871]) (C [74,587,624,871,250,749,457])))),
  (29400813052035, (D 367 (D 58 (C [58,592,440,624,367,334,77]) (D 606 (D 1001 (C [62,624,367,250,1001,863,606]) (C [62,624,367,1006,224,863,606])) (D 1001 (C [62,624,367,250,1001,611,592]) (C [62,624,367,1006,224,611,592])))) (D 606 (D 1001 (C [1001,863,606,440,624,745,250]) (C [224,863,606,440,624,745,1006])) (D 1001 (C [1001,611,592,440,624,745,250]) (C [224,611,592,440,624,745,1006]))))),
  (29469532528771, (D 997 (C [103,350,611,592,440,624,997]) (D 1001 (C [611,592,440,624,745,250,1001]) (C [350,611,592,440,624,745,1006])))),
  (30430465400963, (D 576 (C [60,195,617,1004,117,742,576]) (D 580 (C [617,1004,117,742,324,207,580]) (C [195,617,1004,117,742,324,585]))))
]

private theorem pass89 : block89.all approved = true := by decide +kernel

private def block90 : List (Nat × Cert) := [
  (30465965990019, (D 604 (D 994 (C [60,195,617,878,117,994,604]) (C [60,195,617,878,999,483,604])) (D 994 (C [195,617,878,117,994,730,613]) (C [195,617,878,999,483,730,613])))),
  (30534685466755, (D 994 (C [60,195,617,878,117,994,604]) (D 999 (C [60,195,617,878,999,483,604]) (C [60,195,617,1004,236,483,604])))),
  (24932799258788, (D 577 (C [83,456,577,628,245,870,753]) (D 582 (C [83,582,605,628,245,870,753]) (C [245,870,753,587,309,605,628])))),
  (24932866367652, (D 744 (D 582 (C [83,582,605,628,245,744,725]) (C [245,744,725,587,309,605,628])) (D 582 (C [83,582,605,628,245,870,753]) (C [245,870,753,587,309,605,628])))),
  (27131889623204, (D 200 (D 582 (D 619 (C [83,582,619,124,497,744,200]) (C [83,582,605,628,497,744,200])) (D 619 (C [124,497,744,200,587,309,619]) (C [497,744,200,587,309,605,628]))) (D 1001 (C [83,204,171,481,1001,744,725]) (D 241 (C [83,204,241,124,497,744,725]) (D 582 (D 619 (C [83,582,619,124,245,744,725]) (C [83,582,605,628,245,744,725])) (D 619 (C [124,245,744,725,587,309,619]) (C [245,744,725,587,309,605,628]))))))),
  (24932933476516, (D 744 (C [200,587,309,605,628,245,744]) (D 749 (C [200,587,309,605,628,749,457]) (C [587,309,605,628,245,870,753])))),
  (27131956732068, (D 721 (D 57 (C [38,348,721,457,200,587,57]) (D 596 (D 744 (D 619 (C [200,587,309,619,124,497,744]) (C [200,587,309,66,628,497,744])) (D 619 (C [457,200,587,309,619,124,749]) (C [457,200,587,309,66,628,749]))) (C [721,457,200,587,309,66,600]))) (D 744 (D 619 (C [124,497,744,200,587,309,619]) (C [497,744,200,587,309,605,628])) (D 619 (C [124,749,457,200,587,309,619]) (C [749,457,200,587,309,605,628]))))),
  (29330979987620, (D 619 (C [124,749,457,200,587,309,619]) (D 624 (C [124,749,457,200,587,624,871]) (C [749,457,200,587,309,605,628])))),
  (26032278380708, (D 575 (C [112,1003,746,202,575,598,621]) (D 580 (C [112,1003,746,580,442,598,621]) (C [112,1003,746,202,323,584,621])))),
  (26032345489572, (D 746 (D 575 (C [112,1003,746,202,575,598,621]) (C [112,1003,746,580,442,598,621])) (D 575 (C [112,751,732,202,575,598,621]) (C [112,751,732,580,442,598,621])))),
  (28231368745124, (D 71 (D 868 (C [38,348,868,751,732,202,71]) (D 112 (D 575 (D 621 (C [112,751,732,202,575,598,621]) (C [112,751,732,202,575,626,243])) (D 621 (C [112,751,732,580,442,598,621]) (C [112,751,732,580,442,626,243]))) (C [71,122,243,364,751,732,202]))) (D 575 (D 621 (C [81,202,575,598,621,364,751]) (C [81,202,575,626,243,364,751])) (D 621 (C [81,580,442,598,621,364,751]) (C [81,580,442,626,243,364,751]))))),
  (26032412598436, (D 742 (C [81,580,442,598,621,742,324]) (D 746 (C [580,442,598,621,112,1003,746]) (C [81,580,442,598,621,112,751])))),
  (28231435853988, (D 728 (D 185 (D 603 (D 742 (D 621 (C [81,580,442,185,621,742,324]) (C [81,580,442,626,243,742,324])) (D 621 (C [81,580,442,185,621,364,751]) (C [81,580,442,626,243,364,751]))) (C [81,580,442,185,607,728,324])) (C [81,580,190,171,481,728,324])) (D 742 (D 621 (C [81,580,442,598,621,742,324]) (C [81,580,442,626,243,742,324])) (D 621 (C [81,580,442,598,621,364,751]) (C [81,580,442,626,243,364,751]))))),
  (30430459109540, (D 617 (C [81,580,617,1004,243,742,324]) (D 621 (C [81,580,442,598,621,742,324]) (C [81,580,442,626,243,742,324])))),
  (27131893817508, (D 578 (C [124,497,744,578,188,309,619]) (D 582 (C [83,582,619,124,497,744,725]) (C [124,497,744,725,587,309,619])))),
  (27131960926372, (D 578 (D 744 (C [124,497,744,578,188,309,619]) (C [124,749,457,578,188,309,619])) (D 744 (C [124,497,744,200,587,309,619]) (C [124,749,457,200,587,309,619]))))
]

private theorem pass90 : block90.all approved = true := by decide +kernel

private def block91 : List (Nat × Cert) := [
  (29330984181924, (D 578 (D 619 (C [124,749,457,578,188,309,619]) (C [124,749,457,578,188,624,871])) (D 619 (C [124,749,457,200,587,309,619]) (C [124,749,457,200,587,624,871])))),
  (27201787699364, (D 996 (C [606,188,309,619,124,497,996]) (D 1001 (C [863,606,188,309,619,124,1001]) (C [98,863,606,188,309,619,1006])))),
  (29400810954916, (D 440 (D 481 (D 619 (D 1001 (C [863,606,188,309,619,124,1001]) (C [98,863,606,188,309,619,1006])) (D 1001 (C [863,606,188,624,745,124,1001]) (C [98,863,606,188,624,745,1006]))) (D 619 (D 1001 (C [485,606,188,309,619,124,1001]) (C [98,485,606,188,309,619,1006])) (D 1001 (C [485,606,188,624,745,124,1001]) (C [98,485,606,188,624,745,1006])))) (D 481 (C [98,863,606,188,309,444,481]) (D 619 (D 1001 (C [485,606,188,309,619,124,1001]) (C [98,485,606,188,309,619,1006])) (D 1001 (C [485,606,188,624,745,124,1001]) (C [98,485,606,188,624,745,1006])))))),
  (28231372939428, (D 575 (C [626,243,364,751,732,202,575]) (D 580 (C [442,626,243,364,751,732,580]) (C [69,442,626,243,364,751,585])))),
  (28231440048292, (D 580 (D 742 (C [442,626,243,742,324,81,580]) (C [442,626,243,364,751,81,580])) (D 742 (C [69,442,626,243,742,324,585]) (C [69,442,626,243,364,751,585])))),
  (30430463303844, (D 580 (D 617 (C [617,1004,243,742,324,81,580]) (C [442,626,243,742,324,81,580])) (D 617 (C [69,617,1004,243,742,324,585]) (C [69,442,626,243,742,324,585])))),
  (28266940637348, (D 994 (C [69,442,626,243,994,730,613]) (D 999 (C [69,442,626,999,231,730,613]) (C [69,442,626,243,364,1003,613])))),
  (30465963892900, (D 311 (D 352 (D 617 (D 994 (C [69,617,878,243,994,352,613]) (C [69,617,878,999,231,352,613])) (D 994 (C [69,442,626,243,994,352,613]) (C [69,442,626,999,231,352,613]))) (C [362,231,730,613,69,442,311])) (D 352 (D 617 (D 994 (C [69,617,878,243,994,352,613]) (C [69,617,878,999,231,352,613])) (D 994 (C [69,442,626,243,994,352,613]) (C [69,442,626,999,231,352,613]))) (D 617 (D 994 (C [730,613,69,617,878,243,994]) (C [231,730,613,69,617,878,999])) (D 994 (C [730,613,69,442,626,243,994]) (C [231,730,613,69,442,626,999])))))),
  (29330986279076, (D 578 (C [124,749,457,578,188,624,871]) (D 583 (C [124,749,583,606,188,624,871]) (C [124,749,457,200,587,624,871])))),
  (29400813052068, (D 606 (D 1001 (C [863,606,188,624,745,124,1001]) (C [98,863,606,188,624,745,1006])) (D 1001 (C [611,592,188,624,745,124,1001]) (C [98,611,592,188,624,745,1006])))),
  (29469532528804, (D 997 (C [188,624,997,229,350,611,592]) (D 1001 (C [124,1001,611,592,188,624,745]) (C [188,624,745,1006,350,611,592])))),
  (30430465400996, (D 576 (C [69,617,1004,243,742,576,599]) (D 580 (C [617,1004,243,742,324,81,580]) (C [69,617,1004,243,742,324,585])))),
  (30465965990052, (D 604 (D 994 (C [69,617,878,243,994,604,585]) (C [69,617,878,999,231,604,585])) (D 994 (C [69,617,878,243,994,730,613]) (C [69,617,878,999,231,730,613])))),
  (30534685466788, (D 994 (C [69,617,878,243,994,604,585]) (D 999 (C [69,617,878,999,483,604,585]) (C [69,617,1004,110,483,604,585]))))
]

private theorem pass91 : block91.all approved = true := by decide +kernel

def blocks : List (List (Nat × Cert)) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,block27,block28,block29,block30,block31,block32,block33,block34,block35,block36,block37,block38,block39,block40,block41,block42,block43,block44,block45,block46,block47,block48,block49,block50,block51,block52,block53,block54,block55,block56,block57,block58,block59,block60,block61,block62,block63,block64,block65,block66,block67,block68,block69,block70,block71,block72,block73,block74,block75,block76,block77,block78,block79,block80,block81,block82,block83,block84,block85,block86,block87,block88,block89,block90,block91]

theorem all_verified : blocks.all (fun block => block.all approved) = true := by
  simp only [blocks, List.all_cons, List.all_nil, Bool.and_true, pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10,pass11,pass12,pass13,pass14,pass15,pass16,pass17,pass18,pass19,pass20,pass21,pass22,pass23,pass24,pass25,pass26,pass27,pass28,pass29,pass30,pass31,pass32,pass33,pass34,pass35,pass36,pass37,pass38,pass39,pass40,pass41,pass42,pass43,pass44,pass45,pass46,pass47,pass48,pass49,pass50,pass51,pass52,pass53,pass54,pass55,pass56,pass57,pass58,pass59,pass60,pass61,pass62,pass63,pass64,pass65,pass66,pass67,pass68,pass69,pass70,pass71,pass72,pass73,pass74,pass75,pass76,pass77,pass78,pass79,pass80,pass81,pass82,pass83,pass84,pass85,pass86,pass87,pass88,pass89,pass90,pass91]

end SendovPhaseData

#print axioms SendovPhaseData.all_verified

/-!
Code table for the nine-mask clique enumeration in `SendovMasks.lean`.
Assemble this file after `SendovMasks.lean` for a Mathlib-only check.
-/

namespace SendovMasks

/-- Pack the mask indices in base 32, starting with the least significant digit. -/
def cliqueCode : List (Fin 28) → Nat
  | [] => 0
  | m :: rest => m.val + 32 * cliqueCode rest

/-- Read the mask index at a given vertex in the packed clique. -/
def tagAt (code slot : Nat) : Fin 28 := Fin.ofNat 28 ((code / 32 ^ slot) % 32)

private theorem tagAt_cliqueCode (xs : List (Fin 28)) (j : Nat) (hj : j < xs.length) :
    tagAt (cliqueCode xs) j = xs[j] := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons m rest ih =>
    have hm : m.val < 32 := m.isLt.trans (by decide)
    cases j with
    | zero => simp [tagAt, cliqueCode, Nat.mod_eq_of_lt hm]
    | succ j =>
      have hdiv : cliqueCode (m :: rest) / 32 = cliqueCode rest := by
        simp [cliqueCode, Nat.add_mul_div_left, Nat.div_eq_of_lt hm]
      have h : j < rest.length := by simpa using hj
      simpa only [tagAt, pow_succ', ← Nat.div_div_eq_div_mul, hdiv, List.getElem_cons_succ]
        using ih j h

theorem tagAt_cliqueCode_ofFn {n : Nat} (v : Fin n → Fin 28) (i : Fin n) :
    tagAt (cliqueCode (List.ofFn v)) i.val = v i := by
  have hi : i.val < (List.ofFn v).length := by simpa only [List.length_ofFn] using i.isLt
  exact (tagAt_cliqueCode (List.ofFn v) i.val hi).trans (List.getElem_ofFn hi)

private def neighborWords : List Nat :=
  [0xfdffffa, 0xfeffff5, 0xfffffea, 0xfffffd5, 0xfffffab, 0xfffff57, 0xffffeaf,
   0xffffd5f, 0xfffeebf, 0xfffdd7f, 0x57abbff, 0xab577ff, 0xfefeeff, 0xfdfddff,
   0x5babbff, 0xa7577ff, 0x6babbff, 0x97577ff, 0xababbff, 0x57577ff, 0xfefeffd,
   0xfdfdffe, 0xabab7ff, 0x5757bff, 0xaba77ff, 0x575bbff, 0xab977ff, 0x576bbff]

private def neighborWord (m : Fin 28) : Nat := neighborWords[m.val]'m.isLt

private theorem rowCheck (m : Fin 28) :
    (List.finRange 28).all (fun j => adjacent m j == (neighborWord m).testBit j.val) = true := by
  fin_cases m <;> decide +kernel

private theorem adjacent_eq (m j : Fin 28) : adjacent m j = (neighborWord m).testBit j.val :=
  beq_iff_eq.mp (List.all_eq_true.mp (rowCheck m) j (List.mem_finRange j))

private theorem cliques_eq_nil_of_length_lt (k : Nat) (pool : List (Fin 28))
    (h : pool.length < k) : cliques k pool = [] := by
  induction k generalizing pool with
  | zero => omega
  | succ k ih =>
    rw [cliques, List.flatMap_eq_nil_iff]
    intro m hm
    have hfilter : (pool.filter fun j => decide (m < j) && adjacent m j).length < pool.length := by
      rw [List.length_filter_lt_length_iff_exists]
      exact ⟨m, hm, by simp⟩
    rw [ih _ (by omega)]
    rfl

private def fastCodes : Nat → List (Fin 28) → List Nat
  | 0, _ => [0]
  | k + 1, pool =>
    if pool.length < k + 1 then []
    else pool.flatMap fun m =>
      let neighbors := neighborWord m
      (fastCodes k (pool.filter fun j => decide (m < j) && neighbors.testBit j.val)).map
        fun rest => m.val + 32 * rest

private theorem fastCodes_eq (k : Nat) (pool : List (Fin 28)) :
    fastCodes k pool = (cliques k pool).map cliqueCode := by
  induction k generalizing pool with
  | zero => rfl
  | succ k ih =>
    by_cases h : pool.length < k + 1
    · simp [fastCodes, h, cliques_eq_nil_of_length_lt _ _ h]
    · simp only [fastCodes, h, if_false, cliques, List.map_flatMap, List.map_map,
        Function.comp_def, cliqueCode, ih, adjacent_eq]

/-- All 1,470 clique codes in lexicographic order of the mask lists.
The groups of at most 20 rows match batches of phase certificates. -/
def knownCodeChunks : List (List Nat) := [
  [24715699851296, 24784419328032, 26983442583584, 24853138804768, 27052162060320,
    29251185315872, 25781925482528, 25850644959264, 28049668214816, 25919364436000,
    28118387691552, 30317410947104, 26987737550880, 27056457027616, 29255480283168,
    27193895981088, 29392919236640, 28053963182112, 28122682658848, 30321705914400],
  [28260121612320, 30459144867872, 29257627766816, 29395066720288, 29463786197024,
    30323853398048, 30461292351520, 30530011828256, 24718954631200, 24787674107936,
    26986697363488, 24856393584672, 27055416840224, 29254440095776, 25784140075040,
    25852859551776, 28051882807328, 25921579028512, 28120602284064, 30319625539616],
  [26987871768608, 27056591245344, 29255614500896, 27194030198816, 29393053454368,
    28054097399840, 28122816876576, 30321840132128, 28260255830048, 30459279085600,
    29257761984544, 29395200938016, 29463920414752, 30323987615776, 30461426569248,
    30530146045984, 24717881937952, 24786601414688, 26985624670240, 24855320891424],
  [27054344146976, 29253367402528, 25783067381792, 25851786858528, 28050810114080,
    25920506335264, 28119529590816, 30318552846368, 26987839262752, 27056558739488,
    29255581995040, 27193997692960, 29393020948512, 28054064893984, 28122784370720,
    30321807626272, 28260223324192, 30459246579744, 29257729478688, 29395168432160],
  [29463887908896, 30323955109920, 30461394063392, 30530113540128, 24719023837216,
    24787743313952, 26986766569504, 24856462790688, 27055486046240, 29254509301792,
    25784176775200, 25852896251936, 28051919507488, 25921615728672, 28120638984224,
    30319662239776, 26987875962912, 27056595439648, 29255618695200, 27194034393120],
  [29393057648672, 28054101594144, 28122821070880, 30321844326432, 28260260024352,
    30459283279904, 29257766178848, 29395205132320, 29463924609056, 30323991810080,
    30461430763552, 30530150240288, 24718954696736, 24787674173472, 26986697429024,
    24856393650208, 27055416905760, 29254440161312, 25784140140576, 25852859617312],
  [28051882872864, 25921579094048, 28120602349600, 30319625605152, 26987871834144,
    27056591310880, 29255614566432, 27194030264352, 29393053519904, 28054097465376,
    28122816942112, 30321840197664, 28260255895584, 30459279151136, 29257762050080,
    29395201003552, 29463920480288, 30323987681312, 30461426634784, 30530146111520],
  [24719023902752, 24787743379488, 26986766635040, 24856462856224, 27055486111776,
    29254509367328, 25784176840736, 25852896317472, 28051919573024, 25921615794208,
    28120639049760, 30319662305312, 26987876028448, 27056595505184, 29255618760736,
    27194034458656, 29393057714208, 28054101659680, 28122821136416, 30321844391968],
  [28260260089888, 30459283345440, 29257766244384, 29395205197856, 29463924674592,
    30323991875616, 30461430829088, 30530150305824, 24717881971744, 24786601448480,
    26985624704032, 24855320925216, 27054344180768, 29253367436320, 25783067415584,
    25851786892320, 28050810147872, 25920506369056, 28119529624608, 30318552880160],
  [26987839296544, 27056558773280, 29255582028832, 27193997726752, 29393020982304,
    28054064927776, 28122784404512, 30321807660064, 28260223357984, 30459246613536,
    29257729512480, 29395168465952, 29463887942688, 30323955143712, 30461394097184,
    30530113573920, 24719023871008, 24787743347744, 26986766603296, 24856462824480],
  [27055486080032, 29254509335584, 25784176808992, 25852896285728, 28051919541280,
    25921615762464, 28120639018016, 30319662273568, 26987875996704, 27056595473440,
    29255618728992, 27194034426912, 29393057682464, 28054101627936, 28122821104672,
    30321844360224, 28260260058144, 30459283313696, 29257766212640, 29395205166112],
  [29463924642848, 30323991843872, 30461430797344, 30530150274080, 24719023904800,
    24787743381536, 26986766637088, 24856462858272, 27055486113824, 29254509369376,
    25784176842784, 25852896319520, 28051919575072, 25921615796256, 28120639051808,
    30319662307360, 26987876030496, 27056595507232, 29255618762784, 27194034460704],
  [29393057716256, 28054101661728, 28122821138464, 30321844394016, 28260260091936,
    30459283347488, 29257766246432, 29395205199904, 29463924676640, 30323991877664,
    30461430831136, 30530150307872, 22449064480864, 22519931441248, 24718954696800,
    22588650917984, 24787674173536, 26986697429088, 22657370394720, 24856393650272],
  [27055416905824, 29254440161376, 24890753388640, 27089776644192, 29288799899744,
    24892900872288, 24895048355936, 27094071611488, 24897195839584, 27096219095136,
    29295242350688, 22485605257312, 25784140140640, 22554324734048, 25852859617376,
    28051882872928, 22623044210784, 25921579094112, 28120602349664, 30319625605216],
  [25990298570848, 28189321826400, 30388345081952, 25991372312672, 25993519796320,
    28192543051872, 25995667279968, 28194690535520, 30393713791072, 22521105846368,
    22589825323104, 26987871834208, 22658544799840, 27056591310944, 29255614566496,
    25991439421536, 27090951049312, 29289974304864, 27194030264416, 29393053519968],
  [22556539326560, 28054097465440, 22625258803296, 28122816942176, 30321840197728,
    24893001535584, 28191536418912, 30390559674464, 28260255895648, 30459279151200,
    22591972806752, 22660692283488, 29257762050144, 25993586905184, 28192610160736,
    29292121788512, 29395201003616, 29463920480352, 22627406286944, 30323987681376],
  [24895149019232, 27094172274784, 30392707158112, 30461426634848, 30530146111584,
    22662839767136, 25995734388832, 28194757644384, 30393780899936, 24897296502880,
    27096319758432, 29295343013984, 26066601349216, 28265624604768, 30464647860320,
    27200472715360, 29399495970912, 28334344081504, 30533367337056, 29468215447648],
  [30602086813792, 27094205829216, 27096353312864, 29295376568416, 27200506269792,
    29399529525344, 28192677269600, 28194824753248, 30393848008800, 28265691713632,
    30464714969184, 29295443677280, 29399596634208, 29468316110944, 30393915117664,
    30464782078048, 30533501554784, 24719023902816, 24787743379552, 26986766635104],
  [24856462856288, 27055486111840, 29254509367392, 24893003632736, 24895151116384,
    27094174371936, 24897298600032, 27096321855584, 29295345111136, 25784176840800,
    25852896317536, 28051919573088, 25921615794272, 28120639049824, 30319662305376,
    25991442567264, 25993590050912, 28192613306464, 25995737534560, 28194760790112],
  [30393784045664, 26987876028512, 27056595505248, 29255618760800, 27194034458720,
    29393057714272, 28054101659744, 28122821136480, 30321844392032, 28260260089952,
    30459283345504, 29257766244448, 29395205197920, 29463924674656, 30323991875680,
    30461430829152, 30530150305888, 27094211072096, 27096358555744, 29295381811296],
  [27200511512672, 29399534768224, 28192682512480, 28194829996128, 30393853251680,
    28265696956512, 30464720212064, 29295448920160, 29399601877088, 29468321353824,
    30393920360544, 30464787320928, 30533506797664, 24892901953632, 24895049437280,
    27094072692832, 24897196920928, 27096220176480, 29295243432032, 25991373394016],
  [25993520877664, 28192544133216, 25995668361312, 28194691616864, 30393714872416,
    27094206910560, 27096354394208, 29295377649760, 27200507351136, 29399530606688,
    28192678350944, 28194825834592, 30393849090144, 28265692794976, 30464716050528,
    29295444758624, 29399597715552, 29468317192288, 30393916199008, 30464783159392],
  [30533502636128, 24893003665504, 24895151149152, 27094174404704, 24897298632800,
    27096321888352, 29295345143904, 25991442600032, 25993590083680, 28192613339232,
    25995737567328, 28194760822880, 30393784078432, 27094211104864, 27096358588512,
    29295381844064, 27200511545440, 29399534800992, 28192682545248, 28194830028896],
  [30393853284448, 28265696989280, 30464720244832, 29295448952928, 29399601909856,
    29468321386592, 30393920393312, 30464787353696, 30533506830432, 24719023904864,
    24787743381600, 26986766637152, 24856462858336, 27055486113888, 29254509369440,
    24893003634784, 24895151118432, 27094174373984, 24897298602080, 27096321857632],
  [29295345113184, 25784176842848, 25852896319584, 28051919575136, 25921615796320,
    28120639051872, 30319662307424, 25991442569312, 25993590052960, 28192613308512,
    25995737536608, 28194760792160, 30393784047712, 26987876030560, 27056595507296,
    29255618762848, 27194034460768, 29393057716320, 28054101661792, 28122821138528],
  [30321844394080, 28260260092000, 30459283347552, 29257766246496, 29395205199968,
    29463924676704, 30323991877728, 30461430831200, 30530150307936, 27094211074144,
    27096358557792, 29295381813344, 27200511514720, 29399534770272, 28192682514528,
    28194829998176, 30393853253728, 28265696958560, 30464720214112, 29295448922208],
  [29399601879136, 29468321355872, 30393920362592, 30464787322976, 30533506799712,
    24893003668576, 24895151152224, 27094174407776, 24897298635872, 27096321891424,
    29295345146976, 25991442603104, 25993590086752, 28192613342304, 25995737570400,
    28194760825952, 30393784081504, 27094211107936, 27096358591584, 29295381847136],
  [27200511548512, 29399534804064, 28192682548320, 28194830031968, 30393853287520,
    28265696992352, 30464720247904, 29295448956000, 29399601912928, 29468321389664,
    30393920396384, 30464787356768, 30533506833504, 24892901954688, 24895049438336,
    27094072693888, 24897196921984, 27096220177536, 29295243433088, 25991373395072],
  [25993520878720, 28192544134272, 25995668362368, 28194691617920, 30393714873472,
    27094206911616, 27096354395264, 29295377650816, 27200507352192, 29399530607744,
    28192678352000, 28194825835648, 30393849091200, 28265692796032, 30464716051584,
    29295444759680, 29399597716608, 29468317193344, 30393916200064, 30464783160448],
  [30533502637184, 24893003666560, 24895151150208, 27094174405760, 24897298633856,
    27096321889408, 29295345144960, 25991442601088, 25993590084736, 28192613340288,
    25995737568384, 28194760823936, 30393784079488, 27094211105920, 27096358589568,
    29295381845120, 27200511546496, 29399534802048, 28192682546304, 28194830029952],
  [30393853285504, 28265696990336, 30464720245888, 29295448953984, 29399601910912,
    29468321387648, 30393920394368, 30464787354752, 30533506831488, 24893003668608,
    24895151152256, 27094174407808, 24897298635904, 27096321891456, 29295345147008,
    25991442603136, 25993590086784, 28192613342336, 25995737570432, 28194760825984],
  [30393784081536, 27094211107968, 27096358591616, 29295381847168, 27200511548544,
    29399534804096, 28192682548352, 28194830032000, 30393853287552, 28265696992384,
    30464720247936, 29295448956032, 29399601912960, 29468321389696, 30393920396416,
    30464787356800, 30533506833536, 23514217387073, 23618370344001, 24717881971777],
  [23687089820737, 24786601448513, 26985624704065, 23755809297473, 24855320925249,
    27054344180801, 29253367436353, 24924040401985, 27123063657537, 29322086913089,
    24927261627457, 24929409111105, 27128432366657, 24931556594753, 27130579850305,
    29329603105857, 23584044160065, 25783067415617, 23652763636801, 25851786892353],
  [28050810147905, 23721483113537, 25920506369089, 28119529624641, 30318552880193,
    26023585584193, 28222608839745, 30421632095297, 26025733067841, 26027880551489,
    28226903807041, 26030028035137, 28229051290689, 30428074546241, 23620584936513,
    23689304413249, 26987839296577, 23758023889985, 27056558773313, 29255582028865],
  [26025766622273, 27125278250049, 29324301505601, 27193997726785, 29393020982337,
    23656018416705, 28054064927809, 23724737893441, 28122784404545, 30321807660097,
    24927328736321, 28225863619649, 30424886875201, 28260223358017, 30459246613569,
    23691451896897, 23760171373633, 29257729512513, 26027914105921, 28226937361473],
  [29326448989249, 29395168465985, 29463887942721, 23726885377089, 30323955143745,
    24929476219969, 27128499475521, 30427034358849, 30461394097217, 30530113573953,
    23762318857281, 26030061589569, 28229084845121, 30428108100673, 24931623703617,
    27130646959169, 29329670214721, 26067642553409, 28266665808961, 30465689064513],
  [27201513919553, 29400537175105, 28335385285697, 30534408541249, 29469256651841,
    30603128017985, 27128566584385, 27130714068033, 29329737323585, 27201581028417,
    29400604283969, 28227038024769, 28229185508417, 30428208763969, 28266766472257,
    30465789727809, 29329804432449, 29400671392833, 29469390869569, 30428275872833],
  [30465856836673, 30534576313409, 24719023871041, 24787743347777, 26986766603329,
    24856462824513, 27055486080065, 29254509335617, 24927329784897, 24929477268545,
    27128500524097, 24931624752193, 27130648007745, 29329671263297, 25784176809025,
    25852896285761, 28051919541313, 25921615762497, 28120639018049, 30319662273601],
  [26025768719425, 26027916203073, 28226939458625, 26030063686721, 28229086942273,
    30428110197825, 26987875996737, 27056595473473, 29255618729025, 27194034426945,
    29393057682497, 28054101627969, 28122821104705, 30321844360257, 28260260058177,
    30459283313729, 29257766212673, 29395205166145, 29463924642881, 30323991843905],
  [30461430797377, 30530150274113, 27128569730113, 27130717213761, 29329740469313,
    27201584174145, 29400607429697, 28227041170497, 28229188654145, 30428211909697,
    28266769617985, 30465792873537, 29329807578177, 29400674538561, 29469394015297,
    30428279018561, 30465859982401, 30534579459137, 24927261692993, 24929409176641],
  [27128432432193, 24931556660289, 27130579915841, 29329603171393, 26025733133377,
    26027880617025, 28226903872577, 26030028100673, 28229051356225, 30428074611777,
    27128566649921, 27130714133569, 29329737389121, 27201581093953, 29400604349505,
    28227038090305, 28229185573953, 30428208829505, 28266766537793, 30465789793345],
  [29329804497985, 29400671458369, 29469390935105, 30428275938369, 30465856902209,
    30534576378945, 24927329883201, 24929477366849, 27128500622401, 24931624850497,
    27130648106049, 29329671361601, 26025768817729, 26027916301377, 28226939556929,
    26030063785025, 28229087040577, 30428110296129, 27128569828417, 27130717312065],
  [29329740567617, 27201584272449, 29400607528001, 28227041268801, 28229188752449,
    30428212008001, 28266769716289, 30465792971841, 29329807676481, 29400674636865,
    29469394113601, 30428279116865, 30465860080705, 30534579557441, 24719023904833,
    24787743381569, 26986766637121, 24856462858305, 27055486113857, 29254509369409],
  [24927329818689, 24929477302337, 27128500557889, 24931624785985, 27130648041537,
    29329671297089, 25784176842817, 25852896319553, 28051919575105, 25921615796289,
    28120639051841, 30319662307393, 26025768753217, 26027916236865, 28226939492417,
    26030063720513, 28229086976065, 30428110231617, 26987876030529, 27056595507265],
  [29255618762817, 27194034460737, 29393057716289, 28054101661761, 28122821138497,
    30321844394049, 28260260091969, 30459283347521, 29257766246465, 29395205199937,
    29463924676673, 30323991877697, 30461430831169, 30530150307905, 27128569763905,
    27130717247553, 29329740503105, 27201584207937, 29400607463489, 28227041204289],
  [28229188687937, 30428211943489, 28266769651777, 30465792907329, 29329807611969,
    29400674572353, 29469394049089, 30428279052353, 30465860016193, 30534579492929,
    24927329884225, 24929477367873, 27128500623425, 24931624851521, 27130648107073,
    29329671362625, 26025768818753, 26027916302401, 28226939557953, 26030063786049],
  [28229087041601, 30428110297153, 27128569829441, 27130717313089, 29329740568641,
    27201584273473, 29400607529025, 28227041269825, 28229188753473, 30428212009025,
    28266769717313, 30465792972865, 29329807677505, 29400674637889, 29469394114625,
    30428279117889, 30465860081729, 30534579558465, 24927261693057, 24929409176705],
  [27128432432257, 24931556660353, 27130579915905, 29329603171457, 26025733133441,
    26027880617089, 28226903872641, 26030028100737, 28229051356289, 30428074611841,
    27128566649985, 27130714133633, 29329737389185, 27201581094017, 29400604349569,
    28227038090369, 28229185574017, 30428208829569, 28266766537857, 30465789793409],
  [29329804498049, 29400671458433, 29469390935169, 30428275938433, 30465856902273,
    30534576379009, 24927329883265, 24929477366913, 27128500622465, 24931624850561,
    27130648106113, 29329671361665, 26025768817793, 26027916301441, 28226939556993,
    26030063785089, 28229087040641, 30428110296193, 27128569828481, 27130717312129],
  [29329740567681, 27201584272513, 29400607528065, 28227041268865, 28229188752513,
    30428212008065, 28266769716353, 30465792971905, 29329807676545, 29400674636929,
    29469394113665, 30428279116929, 30465860080769, 30534579557505, 24927329884321,
    24929477367969, 27128500623521, 24931624851617, 27130648107169, 29329671362721],
  [26025768818849, 26027916302497, 28226939558049, 26030063786145, 28229087041697,
    30428110297249, 27128569829537, 27130717313185, 29329740568737, 27201584273569,
    29400607529121, 28227041269921, 28229188753569, 30428212009121, 28266769717409,
    30465792972961, 29329807677601, 29400674637985, 29469394114721, 30428279117985],
  [30465860081825, 30534579558561, 24719023904866, 24787743381602, 26986766637154,
    24856462858338, 27055486113890, 29254509369442, 24927329818722, 24929477302370,
    27128500557922, 24931624786018, 27130648041570, 29329671297122, 24893003634786,
    24895151118434, 27094174373986, 24897298602082, 27096321857634, 29295345113186],
  [24932799191138, 24932866300002, 27131889555554, 24932933408866, 27131956664418,
    29330979919970, 25784176842850, 25852896319586, 28051919575138, 25921615796322,
    28120639051874, 30319662307426, 26025768753250, 26027916236898, 28226939492450,
    26030063720546, 28229086976098, 30428110231650, 25991442569314, 25993590052962],
  [28192613308514, 25995737536610, 28194760792162, 30393784047714, 26032278313058,
    26032345421922, 28231368677474, 26032412530786, 28231435786338, 30430459041890,
    26987876030562, 27056595507298, 29255618762850, 27194034460770, 29393057716322,
    28054101661794, 28122821138530, 30321844394082, 28260260092002, 30459283347554],
  [29257766246498, 29395205199970, 29463924676706, 30323991877730, 30461430831202,
    30530150307938, 27128569763938, 27130717247586, 29329740503138, 27201584207970,
    29400607463522, 28227041204322, 28229188687970, 30428211943522, 28266769651810,
    30465792907362, 29329807612002, 29400674572386, 29469394049122, 30428279052386],
  [30465860016226, 30534579492962, 27094211074146, 27096358557794, 29295381813346,
    27200511514722, 29399534770274, 28192682514530, 28194829998178, 30393853253730,
    28265696958562, 30464720214114, 29295448922210, 29399601879138, 29468321355874,
    30393920362594, 30464787322978, 30533506799714, 27131893749858, 27131960858722],
  [29330984114274, 27201787631714, 29400810887266, 28231372871778, 28231439980642,
    30430463236194, 28266940569698, 30465963825250, 29330986211426, 29400812984418,
    29469532461154, 30430465333346, 30465965922402, 30534685399138, 24927329884258,
    24929477367906, 27128500623458, 24931624851554, 27130648107106, 29329671362658],
  [24932799256674, 24932866365538, 27131889621090, 24932933474402, 27131956729954,
    29330979985506, 26025768818786, 26027916302434, 28226939557986, 26030063786082,
    28229087041634, 30428110297186, 26032278378594, 26032345487458, 28231368743010,
    26032412596322, 28231435851874, 30430459107426, 27128569829474, 27130717313122],
  [29329740568674, 27201584273506, 29400607529058, 28227041269858, 28229188753506,
    30428212009058, 28266769717346, 30465792972898, 29329807677538, 29400674637922,
    29469394114658, 30428279117922, 30465860081762, 30534579558498, 27131893815394,
    27131960924258, 29330984179810, 27201787697250, 29400810952802, 28231372937314],
  [28231440046178, 30430463301730, 28266940635234, 30465963890786, 29330986276962,
    29400813049954, 29469532526690, 30430465398882, 30465965987938, 30534685464674,
    24893003668578, 24895151152226, 27094174407778, 24897298635874, 27096321891426,
    29295345146978, 24932799224930, 24932866333794, 27131889589346, 24932933442658],
  [27131956698210, 29330979953762, 25991442603106, 25993590086754, 28192613342306,
    25995737570402, 28194760825954, 30393784081506, 26032278346850, 26032345455714,
    28231368711266, 26032412564578, 28231435820130, 30430459075682, 27094211107938,
    27096358591586, 29295381847138, 27200511548514, 29399534804066, 28192682548322],
  [28194830031970, 30393853287522, 28265696992354, 30464720247906, 29295448956002,
    29399601912930, 29468321389666, 30393920396386, 30464787356770, 30533506833506,
    27131893783650, 27131960892514, 29330984148066, 27201787665506, 29400810921058,
    28231372905570, 28231440014434, 30430463269986, 28266940603490, 30465963859042],
  [29330986245218, 29400813018210, 29469532494946, 30430465367138, 30465965956194,
    30534685432930, 24932799258722, 24932866367586, 27131889623138, 24932933476450,
    27131956732002, 29330979987554, 26032278380642, 26032345489506, 28231368745058,
    26032412598370, 28231435853922, 30430459109474, 27131893817442, 27131960926306],
  [29330984181858, 27201787699298, 29400810954850, 28231372939362, 28231440048226,
    30430463303778, 28266940637282, 30465963892834, 29330986279010, 29400813052002,
    29469532528738, 30430465400930, 30465965989986, 30534685466722, 24927329884322,
    24929477367970, 27128500623522, 24931624851618, 27130648107170, 29329671362722],
  [24932799256738, 24932866365602, 27131889621154, 24932933474466, 27131956730018,
    29330979985570, 26025768818850, 26027916302498, 28226939558050, 26030063786146,
    28229087041698, 30428110297250, 26032278378658, 26032345487522, 28231368743074,
    26032412596386, 28231435851938, 30430459107490, 27128569829538, 27130717313186],
  [29329740568738, 27201584273570, 29400607529122, 28227041269922, 28229188753570,
    30428212009122, 28266769717410, 30465792972962, 29329807677602, 29400674637986,
    29469394114722, 30428279117986, 30465860081826, 30534579558562, 27131893815458,
    27131960924322, 29330984179874, 27201787697314, 29400810952866, 28231372937378],
  [28231440046242, 30430463301794, 28266940635298, 30465963890850, 29330986277026,
    29400813050018, 29469532526754, 30430465398946, 30465965988002, 30534685464738,
    24932799258786, 24932866367650, 27131889623202, 24932933476514, 27131956732066,
    29330979987618, 26032278380706, 26032345489570, 28231368745122, 26032412598434],
  [28231435853986, 30430459109538, 27131893817506, 27131960926370, 29330984181922,
    27201787699362, 29400810954914, 28231372939426, 28231440048290, 30430463303842,
    28266940637346, 30465963892898, 29330986279074, 29400813052066, 29469532528802,
    30430465400994, 30465965990050, 30534685466786, 24893003668611, 24895151152259],
  [27094174407811, 24897298635907, 27096321891459, 29295345147011, 24932799224963,
    24932866333827, 27131889589379, 24932933442691, 27131956698243, 29330979953795,
    25991442603139, 25993590086787, 28192613342339, 25995737570435, 28194760825987,
    30393784081539, 26032278346883, 26032345455747, 28231368711299, 26032412564611],
  [28231435820163, 30430459075715, 27094211107971, 27096358591619, 29295381847171,
    27200511548547, 29399534804099, 28192682548355, 28194830032003, 30393853287555,
    28265696992387, 30464720247939, 29295448956035, 29399601912963, 29468321389699,
    30393920396419, 30464787356803, 30533506833539, 27131893783683, 27131960892547],
  [29330984148099, 27201787665539, 29400810921091, 28231372905603, 28231440014467,
    30430463270019, 28266940603523, 30465963859075, 29330986245251, 29400813018243,
    29469532494979, 30430465367171, 30465965956227, 30534685432963, 24932799258755,
    24932866367619, 27131889623171, 24932933476483, 27131956732035, 29330979987587],
  [26032278380675, 26032345489539, 28231368745091, 26032412598403, 28231435853955,
    30430459109507, 27131893817475, 27131960926339, 29330984181891, 27201787699331,
    29400810954883, 28231372939395, 28231440048259, 30430463303811, 28266940637315,
    30465963892867, 29330986279043, 29400813052035, 29469532528771, 30430465400963],
  [30465965990019, 30534685466755, 24932799258788, 24932866367652, 27131889623204,
    24932933476516, 27131956732068, 29330979987620, 26032278380708, 26032345489572,
    28231368745124, 26032412598436, 28231435853988, 30430459109540, 27131893817508,
    27131960926372, 29330984181924, 27201787699364, 29400810954916, 28231372939428],
  [28231440048292, 30430463303844, 28266940637348, 30465963892900, 29330986279076,
    29400813052068, 29469532528804, 30430465400996, 30465965990052, 30534685466788]
]

def knownCodes : List Nat := knownCodeChunks.flatten

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem fastCodes_check : (fastCodes 9 (List.finRange 28) == knownCodes) = true := by
  decide +kernel

/-- The static code table agrees with the clique enumerator in order. -/
theorem cliques_codes_eq : (cliques 9 (List.finRange 28)).map cliqueCode = knownCodes :=
  (fastCodes_eq 9 (List.finRange 28)).symm.trans (beq_iff_eq.mp fastCodes_check)

/-- Every enumerated nine-clique is supported by the static code table. -/
theorem cliqueCode_mem_knownCodes {xs : List (Fin 28)}
    (hx : xs ∈ cliques 9 (List.finRange 28)) : cliqueCode xs ∈ knownCodes := by
  rw [← cliques_codes_eq]
  exact List.mem_map_of_mem hx

#print axioms tagAt_cliqueCode_ofFn
#print axioms cliques_codes_eq
#print axioms cliqueCode_mem_knownCodes

end SendovMasks


namespace SendovPhaseData

open SendovPhase

/-- Every assignment of a strict phase increase on the tight incidences of nine
point-rows contradicts the verified finite certificate for its sorted masks. -/
theorem noNine_of_lookup
    (lookup : ∀ v : Fin 9 → Fin 28, List.ofFn v ∈ SendovMasks.cliques 9 (List.finRange 28) →
      ∃ t, verify (fun p => (SendovMasks.maskWord (v p)).toNat) [] [] t = true)
    (cell : Fin 9 → Fin 9 → Fin 14) (phase : Fin 9 → Fin 9 → ℝ)
    (rev : ∀ p q, p ≠ q → cell q p = cell p q + 7) (sym : ∀ p q, phase p q = phase q p)
    (far : ∀ p x y, p ≠ x → p ≠ y →
      cell p y ≠ cell p x + 6 ∧ cell p y ≠ cell p x + 7 ∧ cell p y ≠ cell p x + 8)
    (tight : ∀ p x y, p ≠ x → p ≠ y → cell p y = cell p x + 9 → phase p x < phase p y) :
    False := by
  obtain ⟨v, hv, rows⟩ := SendovMasks.exists_masks cell rev far
  obtain ⟨e, he⟩ := SendovMasks.exists_sort hv
  obtain ⟨t, ht⟩ := lookup (v ∘ e) (SendovMasks.sorted_masks_mem_cliques he rev rows)
  let c (p q) := cell (e p) (e q)
  let f (p q) := phase (e p) (e q)
  have F : Frame (fun p => (SendovMasks.maskWord ((v ∘ e) p)).toNat) c f := {
    reverse := fun p q h => rev (e p) (e q) (e.injective.ne h)
    symm := fun p q => sym (e p) (e q)
    fits := fun p q h => rows (e p) (e q) (e.injective.ne h)
    tight := fun p x y hx hy hd => tight (e p) (e x) (e y) (e.injective.ne hx) (e.injective.ne hy) hd
  }
  exact verify_sound F (by simp) (by simp) t ht

theorem of_listed_code {n : Nat} (hn : n ∈ blocks.flatten.map Prod.fst) :
    ∃ t, verify (gridRow n) [] [] t = true := by
  obtain ⟨⟨code, t⟩, hr, rfl⟩ := List.mem_map.mp hn
  obtain ⟨block, hb, ht⟩ := List.mem_flatten.mp hr
  exact ⟨t, List.all_eq_true.mp (List.all_eq_true.mp all_verified block hb) _ ht⟩

end SendovPhaseData


namespace SendovPhaseData

open SendovPhase

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem listed_eq_known : blocks.flatten.map Prod.fst = SendovMasks.knownCodes := by
  rfl

/-- A nine-point assignment is impossible with fourteen angular cells and
strict phase growth at incidences spaced nine cells apart. -/
theorem noNine (cell : Fin 9 → Fin 9 → Fin 14) (phase : Fin 9 → Fin 9 → ℝ)
    (rev : ∀ p q, p ≠ q → cell q p = cell p q + 7) (sym : ∀ p q, phase p q = phase q p)
    (far : ∀ p x y, p ≠ x → p ≠ y →
      cell p y ≠ cell p x + 6 ∧ cell p y ≠ cell p x + 7 ∧ cell p y ≠ cell p x + 8)
    (tight : ∀ p x y, p ≠ x → p ≠ y → cell p y = cell p x + 9 → phase p x < phase p y) :
    False := by
  apply noNine_of_lookup _ cell phase rev sym far tight
  intro v hv
  let code := SendovMasks.cliqueCode (List.ofFn v)
  have listed : code ∈ blocks.flatten.map Prod.fst := by
    rw [listed_eq_known]
    exact SendovMasks.cliqueCode_mem_knownCodes hv
  have hr : gridRow code = fun p => (SendovMasks.maskWord (v p)).toNat := by
    funext p
    change (SendovMasks.maskWord (SendovMasks.tagAt code p.val)).toNat = _
    rw [show SendovMasks.tagAt code p.val = v p from SendovMasks.tagAt_cliqueCode_ofFn v p]
  simpa only [hr] using of_listed_code listed

end SendovPhaseData

#print axioms SendovPhaseData.noNine


namespace SendovResearch

open Real EuclideanGeometry

/-- The n = 4 specialization of the second lower-bound step. -/
theorem large_angle_nine (S : Finset ℂ) (hS : 9 ≤ S.card) :
    ∃ x ∈ S, ∃ p ∈ S, ∃ y ∈ S, x ≠ p ∧ y ≠ p ∧ x ≠ y ∧ 5 * π / 7 ≤ angle x p y :=
  SendovNine.angle_of_obstruction SendovPhaseData.noNine S hS

/-- The entire lower plateau for n = 4, with both endpoints included. -/
theorem sendov_nine_ten {N : ℕ} (hN : 9 ≤ N) (hN' : N ≤ 10) :
    minimaxAngle N = 5 * π / 7 :=
  nine_ten_of_obstruction SendovPhaseData.noNine hN hN'

/-- The registered formula with n = 4 on its lower branch. -/
theorem sendov_four_lower {N : ℕ} (h1 : 2 ^ (4-1) < N) (h2 : N ≤ 2 ^ (4-1) + 2 ^ (4-3)) :
    minimaxAngle N =
      if 2 ^ (4-1) + 2 ^ (4-3) < N then (1 - 1 / (4 : ℝ)) * π
      else (1 - 2 / (2 * (4 : ℝ) - 1)) * π := by
  rw [if_neg (not_lt_of_ge h2), sendov_nine_ten (by omega) (by omega)]
  ring

end SendovResearch

#print axioms SendovResearch.large_angle_nine
#print axioms SendovResearch.sendov_nine_ten
#print axioms SendovResearch.sendov_four_lower
