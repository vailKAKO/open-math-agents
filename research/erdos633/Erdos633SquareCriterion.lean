/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib

/-!
# The square-tiling criterion in Erdős problem 633

This proves the exact original `Erdos633.isCuttable_iff_isSquare_of_linearIndependent`
in a separate namespace. The source is `FormalConjectures/ErdosProblems/633.lean` at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

The source cites Alexander Soifer, *Is There Anything Beyond the Solution?*
(2009), doi:10.1007/978-0-387-74652-4_6. His Problem 6.4 addresses uniqueness
for square-size subdivisions under both independence hypotheses. The boundary
relation is described by Michael Beeson in *Tiling triangle ABC with congruent
triangles similar to ABC*, §6–7.
Here the length relation and the two independence hypotheses force the square
count by taking the determinant of an integer matrix in dimension three.
-/

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-!
The local-angle argument, down to the corner multiplicity identity, is extracted from
the accepted Left to Solve proof of Erdos633.exists_isSimiliCuttable_iff_ne_zero_two_three_five,
credited to @TheWaler, Git blob fda427acdf97f3051d28a5aa30473c7e0543276a.
The extraction uses the supplied family of triangles at an arbitrary reference index.
-/
namespace Kako.Geometry.Unit06.AngleRigidity

open Affine MeasureTheory
open scoped EuclideanGeometry Similar NNReal Real Classical

private lemma affineCombination_eq_imp (T : Triangle ℝ ℝ²) {w₁ w₂ : Fin 3 → ℝ}
    (hw₁ : ∑ i, w₁ i = 1) (hw₂ : ∑ i, w₂ i = 1)
    (h : Finset.univ.affineCombination ℝ T.points w₁ =
      Finset.univ.affineCombination ℝ T.points w₂) : w₁ = w₂ := by
  have hind := T.independent.indicator_eq_of_affineCombination_eq
    Finset.univ Finset.univ w₁ w₂ hw₁ hw₂ h
  simpa using hind

private lemma mem_closedInterior_of_nonneg (T : Triangle ℝ ℝ²) {w : Fin 3 → ℝ}
    (hw : ∑ i, w i = 1) (hnn : ∀ i, 0 ≤ w i) :
    Finset.univ.affineCombination ℝ T.points w ∈ T.closedInterior := by
  rw [T.affineCombination_mem_closedInterior_iff hw]
  intro i
  rw [Fin.sum_univ_three] at hw
  have h0 := hnn 0
  have h1 := hnn 1
  have h2 := hnn 2
  refine ⟨hnn i, ?_⟩
  match i with
  | 0 => linarith
  | 1 => linarith
  | 2 => linarith

private lemma mem_interior_of_pos (T : Triangle ℝ ℝ²) {w : Fin 3 → ℝ}
    (hw : ∑ i, w i = 1) (hpos : ∀ i, 0 < w i) :
    Finset.univ.affineCombination ℝ T.points w ∈ T.interior := by
  rw [T.affineCombination_mem_interior_iff hw]
  intro i
  rw [Fin.sum_univ_three] at hw
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  refine ⟨hpos i, ?_⟩
  match i with
  | 0 => linarith
  | 1 => linarith
  | 2 => linarith

private noncomputable def mk2 (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]

@[simp] private lemma mk2_zero (x y : ℝ) : mk2 x y 0 = x := rfl
@[simp] private lemma mk2_one (x y : ℝ) : mk2 x y 1 = y := rfl

private lemma ext2 {u v : ℝ²} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i <;> assumption

private lemma inner2 (u v : ℝ²) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq2 (u : ℝ²) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

private def cross (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma cross_cramer (u v w : ℝ²) :
    cross u v • w = cross w v • u + cross u w • v := by
  apply ext2 <;> (simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)

private lemma cross_ne_zero_of_triangle (Δ : Triangle ℝ ℝ²) :
    cross (Δ.points 1 - Δ.points 0) (Δ.points 2 - Δ.points 0) ≠ 0 := by
  intro hzero
  have hind := (affineIndependent_iff_linearIndependent_vsub ℝ Δ.points (0 : Fin 3)).mp Δ.independent
  have h10 : Δ.points 1 - Δ.points 0 ≠ 0 :=
    sub_ne_zero.mpr (Δ.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0))
  have hcoord : (Δ.points 1 - Δ.points 0) 0 ≠ 0 ∨ (Δ.points 1 - Δ.points 0) 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact h10 (ext2 h.1 h.2)
  have hex : ∃ t : ℝ, Δ.points 2 - Δ.points 0 = t • (Δ.points 1 - Δ.points 0) := by
    rcases hcoord with h0 | h1
    · refine ⟨(Δ.points 2 - Δ.points 0) 0 / (Δ.points 1 - Δ.points 0) 0, ext2 ?_ ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]
        field_simp [h0]
      · simp only [PiLp.smul_apply, smul_eq_mul]
        simp only [cross] at hzero
        field_simp [h0]
        linarith
    · refine ⟨(Δ.points 2 - Δ.points 0) 1 / (Δ.points 1 - Δ.points 0) 1, ext2 ?_ ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]
        simp only [cross] at hzero
        field_simp [h1]
        linarith
      · simp only [PiLp.smul_apply, smul_eq_mul]
        field_simp [h1]
  rcases hex with ⟨t, ht⟩
  let f : {x : Fin 3 // x ≠ 0} → ℝ := fun x =>
    if x.1 = 1 then t else -1
  have hlin : ∑ x : {x : Fin 3 // x ≠ 0}, f x • (Δ.points x.1 -ᵥ Δ.points 0) = 0 := by
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨x, hx⟩
      fin_cases x <;> simp at hx ⊢
    rw [huniv, Finset.sum_pair (by decide)]
    simp only [f, ↓reduceIte, (by decide : (2 : Fin 3) ≠ 1), vsub_eq_sub, neg_one_smul]
    rw [ht, add_neg_cancel]
  have hf := Fintype.linearIndependent_iff.mp hind f hlin ⟨2, by decide⟩
  simp only [f, (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte] at hf
  norm_num at hf

private noncomputable def bary (Δ : Triangle ℝ ℝ²) (x : ℝ²) : Fin 3 → ℝ
  | 0 => cross (Δ.points 1 - x) (Δ.points 2 - x) /
      cross (Δ.points 1 - Δ.points 0) (Δ.points 2 - Δ.points 0)
  | 1 => cross (x - Δ.points 0) (Δ.points 2 - Δ.points 0) /
      cross (Δ.points 1 - Δ.points 0) (Δ.points 2 - Δ.points 0)
  | 2 => cross (Δ.points 1 - Δ.points 0) (x - Δ.points 0) /
      cross (Δ.points 1 - Δ.points 0) (Δ.points 2 - Δ.points 0)

private lemma bary_sum (Δ : Triangle ℝ ℝ²) (x : ℝ²) : ∑ k : Fin 3, bary Δ x k = 1 := by
  have hD := cross_ne_zero_of_triangle Δ
  rw [Fin.sum_univ_three]
  simp only [bary, cross, PiLp.sub_apply] at hD ⊢
  field_simp [hD]
  ring

private lemma bary_affineCombination (Δ : Triangle ℝ ℝ²) (x : ℝ²) :
    Finset.univ.affineCombination ℝ Δ.points (bary Δ x) = x := by
  have hD := cross_ne_zero_of_triangle Δ
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (bary_sum Δ x), Fin.sum_univ_three]
  simp only [cross, PiLp.sub_apply] at hD
  apply ext2 <;>
    (simp only [bary, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul];
      field_simp [hD]; ring)

private lemma bary_unique (Δ : Triangle ℝ ℝ²) {w : Fin 3 → ℝ} (hw : ∑ k, w k = 1)
    {x : ℝ²} (hx : Finset.univ.affineCombination ℝ Δ.points w = x) : w = bary Δ x :=
  affineCombination_eq_imp Δ hw (bary_sum Δ x) (hx.trans (bary_affineCombination Δ x).symm)

private lemma mem_closedInterior_iff_bary (Δ : Triangle ℝ ℝ²) (x : ℝ²) :
    x ∈ Δ.closedInterior ↔ ∀ k : Fin 3, 0 ≤ bary Δ x k := by
  constructor
  · rintro ⟨w, hw, hwI, rfl⟩
    rw [← bary_unique Δ hw rfl]
    exact fun k => (hwI k).1
  · intro hnn
    rw [← bary_affineCombination Δ x]
    exact mem_closedInterior_of_nonneg Δ (bary_sum Δ x) hnn

private lemma mem_interior_iff_bary (Δ : Triangle ℝ ℝ²) (x : ℝ²) :
    x ∈ Δ.interior ↔ ∀ k : Fin 3, 0 < bary Δ x k := by
  constructor
  · rintro ⟨w, hw, hwI, rfl⟩
    rw [← bary_unique Δ hw rfl]
    exact fun k => (hwI k).1
  · intro hpos
    rw [← bary_affineCombination Δ x]
    exact mem_interior_of_pos Δ (bary_sum Δ x) hpos

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  omega

private lemma fin3_sum_perm (f : Fin 3 → ℝ) {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f a + f b + f c = f 0 + f 1 + f 2 := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl <;>
  rcases fin3_cases c with rfl | rfl | rfl <;>
    first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | ring

private lemma bary_point (Δ : Triangle ℝ ℝ²) (k j : Fin 3) :
    bary Δ (Δ.points k) j = if j = k then 1 else 0 := by
  let w : Fin 3 → ℝ := fun i => if i = k then 1 else 0
  have hw : ∑ i : Fin 3, w i = 1 := by simp [w]
  have hcomb : Finset.univ.affineCombination ℝ Δ.points w = Δ.points k := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
    simp [w]
  exact congrFun (bary_unique Δ hw hcomb).symm j

private lemma fin3_bary_eq_point (T : Triangle ℝ ℝ²) {y : ℝ²} {c : Fin 3}
    (h1 : bary T y c = 1) (hnn : ∀ k : Fin 3, 0 ≤ bary T y k) : y = T.points c := by
  have hsum := bary_sum T y
  rw [Fin.sum_univ_three] at hsum
  have h0 : ∀ j : Fin 3, j ≠ c → bary T y j = 0 := by
    intro j hj
    rcases fin3_cases c with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      first | exact absurd rfl hj | linarith [hnn 0, hnn 1, hnn 2]
  rw [← bary_affineCombination T y,
    Finset.affineCombination_eq_linear_combination _ _ _ (bary_sum T y), Fin.sum_univ_three]
  rcases fin3_cases c with rfl | rfl | rfl
  · rw [h1, h0 1 (by decide), h0 2 (by decide)]; simp
  · rw [h1, h0 0 (by decide), h0 2 (by decide)]; simp
  · rw [h1, h0 0 (by decide), h0 1 (by decide)]; simp

private lemma fin3_vec_decomp (T : Triangle ℝ ℝ²) {j a b : Fin 3}
    (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b) (y : ℝ²) :
    y - T.points j =
      bary T y a • (T.points a - T.points j) + bary T y b • (T.points b - T.points j) := by
  have hsum := bary_sum T y
  have hcomb := bary_affineCombination T y
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum, Fin.sum_univ_three] at hcomb
  rw [Fin.sum_univ_three] at hsum
  conv_lhs => rw [← hcomb]
  have h0eq : bary T y 0 = 1 - bary T y 1 - bary T y 2 := by linarith
  rcases fin3_cases j with rfl | rfl | rfl <;>
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hja
    | exact absurd rfl hjb
    | exact absurd rfl hab
    | (apply ext2 <;> (simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0eq]; ring))


private lemma div_pos_iff_neg {a b : ℝ} (hb : b < 0) : 0 < a / b ↔ a < 0 := by
  constructor
  · intro h
    rw [div_pos_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · exact h1
  · intro ha
    exact div_pos_of_neg_of_neg ha hb

private lemma fin3_cross_ne_zero (Δ : Triangle ℝ ℝ²) {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cross (Δ.points b - Δ.points a) (Δ.points c - Δ.points a) ≠ 0 := by
  have hD := cross_ne_zero_of_triangle Δ
  intro hcz
  apply hD
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl <;>
  rcases fin3_cases c with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hac
    | exact absurd rfl hbc
    | (simp only [cross, PiLp.sub_apply] at hcz ⊢; first | linear_combination hcz | linear_combination -hcz)

private def edgeVec (Δ : Triangle ℝ ℝ²) : Fin 3 → ℝ²
  | 0 => Δ.points 2 - Δ.points 1
  | 1 => Δ.points 0 - Δ.points 2
  | 2 => Δ.points 1 - Δ.points 0

private lemma edgeVec_ne_zero (Δ : Triangle ℝ ℝ²) (k : Fin 3) : edgeVec Δ k ≠ 0 := by
  fin_cases k <;>
    exact sub_ne_zero.mpr (Δ.independent.injective.ne (by decide))

private noncomputable def baryDir (Δ : Triangle ℝ ℝ²) (u : ℝ²) (k : Fin 3) : ℝ :=
  cross (edgeVec Δ k) u / cross (Δ.points 1 - Δ.points 0) (Δ.points 2 - Δ.points 0)

private lemma bary_add_smul (Δ : Triangle ℝ ℝ²) (p u : ℝ²) (r : ℝ) (k : Fin 3) :
    bary Δ (p + r • u) k = bary Δ p k + r * baryDir Δ u k := by
  have hD := cross_ne_zero_of_triangle Δ
  simp only [cross, PiLp.sub_apply] at hD
  fin_cases k <;>
    (simp only [bary, baryDir, edgeVec, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]; field_simp [hD]; ring)

private noncomputable def triAngle (Δ : Triangle ℝ ℝ²) : Fin 3 → ℝ
  | 0 => ∠ (Δ.points 1) (Δ.points 0) (Δ.points 2)
  | 1 => ∠ (Δ.points 2) (Δ.points 1) (Δ.points 0)
  | 2 => ∠ (Δ.points 0) (Δ.points 2) (Δ.points 1)

private lemma triAngle_sum (Δ : Triangle ℝ ℝ²) :
    triAngle Δ 0 + triAngle Δ 1 + triAngle Δ 2 = Real.pi := by
  have hne : Δ.points 1 ≠ Δ.points 0 := Δ.independent.injective.ne (by decide)
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (Δ.points 2) hne
  simp only [triAngle]
  rw [EuclideanGeometry.angle_comm (Δ.points 1) (Δ.points 0) (Δ.points 2),
    EuclideanGeometry.angle_comm (Δ.points 0) (Δ.points 2) (Δ.points 1),
    EuclideanGeometry.angle_comm (Δ.points 2) (Δ.points 1) (Δ.points 0)]
  linarith

private lemma triAngle_pos (Δ : Triangle ℝ ℝ²) (k : Fin 3) : 0 < triAngle Δ k := by
  have hnotcol : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      0 < ∠ (Δ.points a) (Δ.points b) (Δ.points c) := by
    intro a b c hab hbc hac
    have hnn : 0 ≤ ∠ (Δ.points a) (Δ.points b) (Δ.points c) := EuclideanGeometry.angle_nonneg _ _ _
    refine lt_of_le_of_ne hnn (Ne.symm ?_)
    intro h0
    have hcol : Collinear ℝ ({Δ.points a, Δ.points b, Δ.points c} : Set ℝ²) := by
      rw [EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
      exact Or.inr (Or.inr (Or.inl h0))
    have hset : ({Δ.points a, Δ.points b, Δ.points c} : Set ℝ²) = Set.range Δ.points := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨a, rfl⟩
        · exact ⟨b, rfl⟩
        · exact ⟨c, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;> simp at hab hbc hac ⊢
    rw [hset] at hcol
    have hnot : ¬ Collinear ℝ (Set.range Δ.points) := by
      rw [collinear_iff_of_mem (Set.mem_range_self (0 : Fin 3))]
      intro ⟨v, hv⟩
      have h1 : ∃ r₁ : ℝ, Δ.points 1 = r₁ • v +ᵥ Δ.points 0 := hv (Δ.points 1) (Set.mem_range_self 1)
      have h2 : ∃ r₂ : ℝ, Δ.points 2 = r₂ • v +ᵥ Δ.points 0 := hv (Δ.points 2) (Set.mem_range_self 2)
      rcases h1 with ⟨r₁, hr₁⟩
      rcases h2 with ⟨r₂, hr₂⟩
      have hsub1 : Δ.points 1 - Δ.points 0 = r₁ • v := by
        rw [hr₁, vadd_eq_add, add_sub_cancel_right]
      have hsub2 : Δ.points 2 - Δ.points 0 = r₂ • v := by
        rw [hr₂, vadd_eq_add, add_sub_cancel_right]
      have hcz : cross (Δ.points 1 - Δ.points 0) (Δ.points 2 - Δ.points 0) = 0 := by
        rw [hsub1, hsub2]
        simp only [cross, PiLp.smul_apply, smul_eq_mul]
        ring
      exact cross_ne_zero_of_triangle Δ hcz
    exact hnot hcol
  fin_cases k
  · exact hnotcol 1 0 2 (by decide) (by decide) (by decide)
  · exact hnotcol 2 1 0 (by decide) (by decide) (by decide)
  · exact hnotcol 0 2 1 (by decide) (by decide) (by decide)

private lemma triAngle_lt_pi (Δ : Triangle ℝ ℝ²) (k : Fin 3) : triAngle Δ k < Real.pi := by
  have hsum := triAngle_sum Δ
  have h0 := triAngle_pos Δ 0
  have h1 := triAngle_pos Δ 1
  have h2 := triAngle_pos Δ 2
  match k with
  | 0 => linarith
  | 1 => linarith
  | 2 => linarith

private noncomputable def unitVec (θ : ℝ) : ℝ² := mk2 (Real.cos θ) (Real.sin θ)

private lemma polar_rep {v : ℝ²} (hv : v ≠ 0) :
    ∃ φ : ℝ, v 0 = ‖v‖ * Real.cos φ ∧ v 1 = ‖v‖ * Real.sin φ := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hnorm : ‖z‖ = ‖v‖ := by
    have hsq1 : ‖z‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [z]
      ring
    have hsq2 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := norm_sq2 v
    nlinarith [norm_nonneg z, norm_nonneg v]
  have hz : z ≠ 0 := by
    intro h
    apply hv
    rw [← norm_eq_zero, ← hnorm, h, norm_zero]
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  refine ⟨z.arg, ?_, ?_⟩
  · have hc := Complex.cos_arg hz
    change Real.cos z.arg = v 0 / ‖z‖ at hc
    rw [← hnorm, hc]
    field_simp [hzn]
  · have hs := Complex.sin_arg z
    change Real.sin z.arg = v 1 / ‖z‖ at hs
    rw [← hnorm, hs]
    field_simp [hzn]

private lemma cross_unitVec_eq_sin {v : ℝ²} {φ : ℝ}
    (h0 : v 0 = ‖v‖ * Real.cos φ) (h1 : v 1 = ‖v‖ * Real.sin φ) (θ : ℝ) :
    cross v (unitVec θ) = ‖v‖ * Real.sin (θ - φ) := by
  simp only [cross, unitVec, mk2_zero, mk2_one, h0, h1, Real.sin_sub]
  ring

private lemma volume_Ico_periodic {P : ℝ → Prop}
    (hP : ∀ θ, P (θ + 2 * Real.pi) ↔ P θ)
    (hmeas : MeasurableSet {θ : ℝ | P θ}) (a : ℝ) :
    volume {θ ∈ Set.Ico 0 (2 * Real.pi) | P θ} =
      volume {θ ∈ Set.Ico a (a + 2 * Real.pi) | P θ} := by
  have hPz : ∀ k : ℤ, ∀ θ, P (θ + (k : ℝ) * (2 * Real.pi)) ↔ P θ := by
    intro k
    refine Int.induction_on k ?_ ?_ ?_
    · intro θ; simp
    · intro n ih θ
      push_cast
      simp only [Int.cast_natCast] at ih
      have : θ + ((n : ℝ) + 1) * (2 * Real.pi) = (θ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by
        ring
      rw [this, hP, ih]
    · intro n ih θ
      push_cast
      have : θ + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
          θ + (-(n : ℝ)) * (2 * Real.pi) := by ring
      rw [← hP, this]
      simpa using ih θ
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊a / (2 * Real.pi)⌋
  let b : ℝ := a - (k : ℝ) * (2 * Real.pi)
  have hb0 : 0 ≤ b := by
    dsimp [b, k]
    have hle : (⌊a / (2 * Real.pi)⌋ : ℝ) ≤ a / (2 * Real.pi) := Int.floor_le _
    have := (le_div_iff₀ h2pi).mp hle
    linarith
  have hb1 : b < 2 * Real.pi := by
    dsimp [b, k]
    have hlt : a / (2 * Real.pi) < (⌊a / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ h2pi).mp hlt
    linarith
  have hshift1 : volume {θ ∈ Set.Ico a (a + 2 * Real.pi) | P θ} =
      volume {θ ∈ Set.Ico b (b + 2 * Real.pi) | P θ} := by
    have hpre : (fun θ : ℝ => ((k : ℝ) * (2 * Real.pi)) + θ) ⁻¹'
        {θ ∈ Set.Ico a (a + 2 * Real.pi) | P θ} =
        {θ ∈ Set.Ico b (b + 2 * Real.pi) | P θ} := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        refine ⟨⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩, ?_⟩
        rw [add_comm] at hp
        exact (hPz k θ).mp hp
      · rintro ⟨⟨h1, h2⟩, hp⟩
        refine ⟨⟨by dsimp [b] at h1; linarith, by dsimp [b] at h2; linarith⟩, ?_⟩
        rw [add_comm]
        exact (hPz k θ).mpr hp
    rw [← hpre, MeasureTheory.measure_preimage_add]
  rw [hshift1]
  have hsplit1 : {θ ∈ Set.Ico 0 (2 * Real.pi) | P θ} =
      {θ ∈ Set.Ico 0 b | P θ} ∪ {θ ∈ Set.Ico b (2 * Real.pi) | P θ} := by
    ext θ
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨⟨h0, h1⟩, hp⟩
      rcases lt_or_ge θ b with hlt | hge
      · exact Or.inl ⟨⟨h0, hlt⟩, hp⟩
      · exact Or.inr ⟨⟨hge, h1⟩, hp⟩
    · rintro (⟨⟨h0, h1⟩, hp⟩ | ⟨⟨h0, h1⟩, hp⟩)
      · exact ⟨⟨h0, lt_trans h1 hb1⟩, hp⟩
      · exact ⟨⟨le_trans hb0 h0, h1⟩, hp⟩
  have hsplit2 : {θ ∈ Set.Ico b (b + 2 * Real.pi) | P θ} =
      {θ ∈ Set.Ico b (2 * Real.pi) | P θ} ∪ {θ ∈ Set.Ico (2 * Real.pi) (b + 2 * Real.pi) | P θ} := by
    ext θ
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨⟨h0, h1⟩, hp⟩
      rcases lt_or_ge θ (2 * Real.pi) with hlt | hge
      · exact Or.inl ⟨⟨h0, hlt⟩, hp⟩
      · exact Or.inr ⟨⟨hge, h1⟩, hp⟩
    · rintro (⟨⟨h0, h1⟩, hp⟩ | ⟨⟨h0, h1⟩, hp⟩)
      · exact ⟨⟨h0, by linarith⟩, hp⟩
      · exact ⟨⟨by linarith, h1⟩, hp⟩
  have hdisj1 : Disjoint {θ ∈ Set.Ico 0 b | P θ} {θ ∈ Set.Ico b (2 * Real.pi) | P θ} := by
    rw [Set.disjoint_left]
    intro θ h1 h2
    linarith [h1.1.2, h2.1.1]
  have hdisj2 : Disjoint {θ ∈ Set.Ico b (2 * Real.pi) | P θ}
      {θ ∈ Set.Ico (2 * Real.pi) (b + 2 * Real.pi) | P θ} := by
    rw [Set.disjoint_left]
    intro θ h1 h2
    linarith [h1.1.2, h2.1.1]
  have hm1 : MeasurableSet {θ ∈ Set.Ico b (2 * Real.pi) | P θ} :=
    measurableSet_Ico.inter hmeas
  have hm2 : MeasurableSet {θ ∈ Set.Ico (2 * Real.pi) (b + 2 * Real.pi) | P θ} :=
    measurableSet_Ico.inter hmeas
  have hshift2 : volume {θ ∈ Set.Ico (2 * Real.pi) (b + 2 * Real.pi) | P θ} =
      volume {θ ∈ Set.Ico 0 b | P θ} := by
    have hpre : (fun θ : ℝ => (2 * Real.pi) + θ) ⁻¹'
        {θ ∈ Set.Ico (2 * Real.pi) (b + 2 * Real.pi) | P θ} =
        {θ ∈ Set.Ico 0 b | P θ} := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        rw [add_comm] at hp
        exact (hP θ).mp hp
      · rintro ⟨⟨h1, h2⟩, hp⟩
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        rw [add_comm]
        exact (hP θ).mpr hp
    rw [← hpre, MeasureTheory.measure_preimage_add]
  rw [hsplit1, hsplit2, measure_union hdisj1 hm1, measure_union hdisj2 hm2, hshift2, add_comm]

private lemma volume_sin_zero (φ : ℝ) :
    volume {θ ∈ Set.Ico 0 (2 * Real.pi) | Real.sin (θ - φ) = 0} = 0 := by
  have hsub : {θ ∈ Set.Ico 0 (2 * Real.pi) | Real.sin (θ - φ) = 0} ⊆
      Set.range (fun k : ℤ => φ + (k : ℝ) * Real.pi) := by
    intro θ hθ
    rcases Real.sin_eq_zero_iff.mp hθ.2 with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  exact ((Set.countable_range _).mono hsub).measure_zero volume

private lemma volume_sin_pos (φ : ℝ) :
    volume {θ ∈ Set.Ico 0 (2 * Real.pi) | 0 < Real.sin (θ - φ)} = ENNReal.ofReal Real.pi := by
  have hper : ∀ θ, (0 < Real.sin (θ + 2 * Real.pi - φ)) ↔ (0 < Real.sin (θ - φ)) := by
    intro θ
    have : θ + 2 * Real.pi - φ = (θ - φ) + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi]
  have hmeas : MeasurableSet {θ : ℝ | 0 < Real.sin (θ - φ)} :=
    (isOpen_lt continuous_const (Real.continuous_sin.comp (continuous_id.sub continuous_const))).measurableSet
  rw [volume_Ico_periodic hper hmeas φ]
  have heq : {θ ∈ Set.Ico φ (φ + 2 * Real.pi) | 0 < Real.sin (θ - φ)} =
      Set.Ioo φ (φ + Real.pi) := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hpos⟩
      refine ⟨?_, ?_⟩
      · refine lt_of_le_of_ne hlo ?_
        rintro rfl
        simp at hpos
      · by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · have : φ + Real.pi - φ = Real.pi := by ring
          rw [this, Real.sin_pi] at hpos
          exact lt_irrefl 0 hpos
        · have hsub : θ - φ = (θ - φ - Real.pi) + Real.pi := by ring
          rw [hsub, Real.sin_add_pi] at hpos
          have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ - φ - Real.pi)
            (by linarith : θ - φ - Real.pi < Real.pi)
          linarith
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨le_of_lt hlo, by linarith [Real.pi_pos]⟩, ?_⟩
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [heq, Real.volume_Ioo, add_sub_cancel_left]

private lemma volume_wedge {e₁ e₂ : ℝ²} (hpos : 0 < cross e₁ e₂) :
    volume {θ ∈ Set.Ico 0 (2 * Real.pi) |
      0 < cross e₁ (unitVec θ) ∧ 0 < cross (unitVec θ) e₂} =
      ENNReal.ofReal (InnerProductGeometry.angle e₁ e₂) := by
  have he1 : e₁ ≠ 0 := by
    intro h; rw [h] at hpos; simp [cross] at hpos
  have he2 : e₂ ≠ 0 := by
    intro h; rw [h] at hpos; simp [cross] at hpos
  have hn1 : 0 < ‖e₁‖ := norm_pos_iff.mpr he1
  have hn2 : 0 < ‖e₂‖ := norm_pos_iff.mpr he2
  obtain ⟨φ₁, h10, h11⟩ := polar_rep he1
  obtain ⟨φ₂, h20, h21⟩ := polar_rep he2
  let α : ℝ := InnerProductGeometry.angle e₁ e₂
  have hα_nn : 0 ≤ α := InnerProductGeometry.angle_nonneg e₁ e₂
  have hα_le : α ≤ Real.pi := InnerProductGeometry.angle_le_pi e₁ e₂
  have hcos : Real.cos α = Real.cos (φ₂ - φ₁) := by
    dsimp [α]
    rw [InnerProductGeometry.cos_angle, inner2, h10, h11, h20, h21, Real.cos_sub]
    field_simp [ne_of_gt hn1, ne_of_gt hn2]
  have hsin_pos : 0 < Real.sin (φ₂ - φ₁) := by
    have hcr : cross e₁ e₂ = ‖e₁‖ * ‖e₂‖ * Real.sin (φ₂ - φ₁) := by
      simp only [cross, h10, h11, h20, h21, Real.sin_sub]
      ring
    nlinarith [mul_pos hn1 hn2]
  have hsin_eq : Real.sin α = Real.sin (φ₂ - φ₁) := by
    have hsq1 := Real.sin_sq_add_cos_sq α
    have hsq2 := Real.sin_sq_add_cos_sq (φ₂ - φ₁)
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi hα_nn hα_le
    rw [hcos] at hsq1
    nlinarith
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα_nn ?_
    intro h
    rw [← h, Real.sin_zero] at hsin_eq
    linarith
  have hα_lt : α < Real.pi := by
    refine lt_of_le_of_ne hα_le ?_
    intro h
    rw [h, Real.sin_pi] at hsin_eq
    linarith
  have h20' : e₂ 0 = ‖e₂‖ * Real.cos (φ₁ + α) := by
    rw [h20]
    congr 1
    rw [Real.cos_add, hcos, hsin_eq, ← Real.cos_add]
    ring_nf
  have h21' : e₂ 1 = ‖e₂‖ * Real.sin (φ₁ + α) := by
    rw [h21]
    congr 1
    rw [Real.sin_add, hcos, hsin_eq, ← Real.sin_add]
    ring_nf
  have hset : {θ ∈ Set.Ico 0 (2 * Real.pi) |
      0 < cross e₁ (unitVec θ) ∧ 0 < cross (unitVec θ) e₂} =
      {θ ∈ Set.Ico 0 (2 * Real.pi) |
        0 < Real.sin (θ - φ₁) ∧ 0 < Real.sin (φ₁ + α - θ)} := by
    ext θ
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ => and_congr ?_ ?_
    · rw [cross_unitVec_eq_sin h10 h11]
      exact mul_pos_iff_of_pos_left hn1
    · have hcr2 : cross (unitVec θ) e₂ = ‖e₂‖ * Real.sin (φ₁ + α - θ) := by
        have hswap : cross (unitVec θ) e₂ = -cross e₂ (unitVec θ) := by simp [cross]; ring
        rw [hswap, cross_unitVec_eq_sin h20' h21']
        have : φ₁ + α - θ = -(θ - (φ₁ + α)) := by ring
        rw [this, Real.sin_neg]
        ring
      rw [hcr2]
      exact mul_pos_iff_of_pos_left hn2
  rw [hset]
  have hper : ∀ θ,
      (0 < Real.sin (θ + 2 * Real.pi - φ₁) ∧ 0 < Real.sin (φ₁ + α - (θ + 2 * Real.pi))) ↔
      (0 < Real.sin (θ - φ₁) ∧ 0 < Real.sin (φ₁ + α - θ)) := by
    intro θ
    have h1 : θ + 2 * Real.pi - φ₁ = (θ - φ₁) + 2 * Real.pi := by ring
    have h2 : φ₁ + α - (θ + 2 * Real.pi) = (φ₁ + α - θ) - 2 * Real.pi := by ring
    rw [h1, h2, Real.sin_add_two_pi, Real.sin_sub_two_pi]
  have hmeas : MeasurableSet {θ : ℝ | 0 < Real.sin (θ - φ₁) ∧ 0 < Real.sin (φ₁ + α - θ)} :=
    ((isOpen_lt continuous_const (Real.continuous_sin.comp (continuous_id.sub continuous_const))).inter
      (isOpen_lt continuous_const (Real.continuous_sin.comp (continuous_const.sub continuous_id)))).measurableSet
  rw [volume_Ico_periodic hper hmeas φ₁]
  have heq : {θ ∈ Set.Ico φ₁ (φ₁ + 2 * Real.pi) |
      0 < Real.sin (θ - φ₁) ∧ 0 < Real.sin (φ₁ + α - θ)} = Set.Ioo φ₁ (φ₁ + α) := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hs1, hs2⟩
      have hgt : φ₁ < θ := by
        refine lt_of_le_of_ne hlo ?_
        rintro rfl
        simp at hs1
      have hltpi : θ < φ₁ + Real.pi := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt'
        · have : φ₁ + Real.pi - φ₁ = Real.pi := by ring
          rw [this, Real.sin_pi] at hs1
          exact lt_irrefl 0 hs1
        · have hsub : θ - φ₁ = (θ - φ₁ - Real.pi) + Real.pi := by ring
          rw [hsub, Real.sin_add_pi] at hs1
          have hsp := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ - φ₁ - Real.pi)
            (by linarith : θ - φ₁ - Real.pi < Real.pi)
          linarith
      refine ⟨hgt, ?_⟩
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt'
      · have : φ₁ + α - (φ₁ + α) = 0 := by ring
        rw [this, Real.sin_zero] at hs2
        exact lt_irrefl 0 hs2
      · have hsn := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith : φ₁ + α - θ < 0)
          (by linarith : -Real.pi < φ₁ + α - θ)
        linarith
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨le_of_lt hlo, by linarith [Real.pi_pos]⟩, ?_, ?_⟩
      · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      · exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [heq, Real.volume_Ioo, add_sub_cancel_left]

private noncomputable def localAngle (Δ : Triangle ℝ ℝ²) (p : ℝ²) : ℝ :=
  if p ∉ Δ.closedInterior then 0
  else if p ∈ Δ.interior then 2 * Real.pi
  else if p = Δ.points 0 then triAngle Δ 0
  else if p = Δ.points 1 then triAngle Δ 1
  else if p = Δ.points 2 then triAngle Δ 2
  else Real.pi

private lemma localAngle_nonneg (Δ : Triangle ℝ ℝ²) (p : ℝ²) : 0 ≤ localAngle Δ p := by
  unfold localAngle
  split_ifs <;>
    first
    | exact le_refl 0
    | positivity
    | exact le_of_lt (triAngle_pos Δ _)

private def closedArc (Δ : Triangle ℝ ℝ²) (p : ℝ²) (r : ℝ) : Set ℝ :=
  {θ ∈ Set.Ico 0 (2 * Real.pi) | p + r • unitVec θ ∈ Δ.closedInterior}

private def openArc (Δ : Triangle ℝ ℝ²) (p : ℝ²) (r : ℝ) : Set ℝ :=
  {θ ∈ Set.Ico 0 (2 * Real.pi) | p + r • unitVec θ ∈ Δ.interior}

private lemma exists_radius_arc (Δ : Triangle ℝ ℝ²) (p : ℝ²) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      closedArc Δ p r =ᵐ[volume] openArc Δ p r ∧
      MeasurableSet (openArc Δ p r) ∧
      volume (openArc Δ p r) = ENNReal.ofReal (localAngle Δ p) := by
  have hD := cross_ne_zero_of_triangle Δ
  let D : ℝ := cross (Δ.points 1 - Δ.points 0) (Δ.points 2 - Δ.points 0)
  let M : ℝ := 1 +
    ((|edgeVec Δ 0 0| + |edgeVec Δ 0 1|) + (|edgeVec Δ 1 0| + |edgeVec Δ 1 1|) +
      (|edgeVec Δ 2 0| + |edgeVec Δ 2 1|)) / |D|
  have hM_pos : 0 < M := by
    have hDabs : 0 < |D| := abs_pos.mpr hD
    have hnum : 0 ≤ (|edgeVec Δ 0 0| + |edgeVec Δ 0 1|) + (|edgeVec Δ 1 0| + |edgeVec Δ 1 1|) +
        (|edgeVec Δ 2 0| + |edgeVec Δ 2 1|) := by positivity
    have := div_nonneg hnum (le_of_lt hDabs)
    linarith
  have hbaryDir_bound : ∀ (k : Fin 3) (θ : ℝ), |baryDir Δ (unitVec θ) k| ≤ M := by
    intro k θ
    have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have hcr : |cross (edgeVec Δ k) (unitVec θ)| ≤ |edgeVec Δ k 0| + |edgeVec Δ k 1| := by
      simp only [cross, unitVec, mk2_zero, mk2_one]
      calc |edgeVec Δ k 0 * Real.sin θ - edgeVec Δ k 1 * Real.cos θ|
          ≤ |edgeVec Δ k 0 * Real.sin θ| + |edgeVec Δ k 1 * Real.cos θ| := abs_sub _ _
        _ = |edgeVec Δ k 0| * |Real.sin θ| + |edgeVec Δ k 1| * |Real.cos θ| := by
            rw [abs_mul, abs_mul]
        _ ≤ |edgeVec Δ k 0| * 1 + |edgeVec Δ k 1| * 1 := by
            gcongr
        _ = |edgeVec Δ k 0| + |edgeVec Δ k 1| := by ring
    have hdiv : |baryDir Δ (unitVec θ) k| ≤ (|edgeVec Δ k 0| + |edgeVec Δ k 1|) / |D| := by
      dsimp only [baryDir, D]
      rw [abs_div]
      exact div_le_div_of_nonneg_right hcr (abs_nonneg D)
    have hle : (|edgeVec Δ k 0| + |edgeVec Δ k 1|) / |D| ≤ M := by
      dsimp only [M]
      have hDabs : 0 < |D| := abs_pos.mpr hD
      have hsub : |edgeVec Δ k 0| + |edgeVec Δ k 1| ≤
          (|edgeVec Δ 0 0| + |edgeVec Δ 0 1|) + (|edgeVec Δ 1 0| + |edgeVec Δ 1 1|) +
          (|edgeVec Δ 2 0| + |edgeVec Δ 2 1|) := by
        match k with
        | 0 => linarith [abs_nonneg (edgeVec Δ 0 0), abs_nonneg (edgeVec Δ 0 1),
            abs_nonneg (edgeVec Δ 1 0), abs_nonneg (edgeVec Δ 1 1),
            abs_nonneg (edgeVec Δ 2 0), abs_nonneg (edgeVec Δ 2 1)]
        | 1 => linarith [abs_nonneg (edgeVec Δ 0 0), abs_nonneg (edgeVec Δ 0 1),
            abs_nonneg (edgeVec Δ 1 0), abs_nonneg (edgeVec Δ 1 1),
            abs_nonneg (edgeVec Δ 2 0), abs_nonneg (edgeVec Δ 2 1)]
        | 2 => linarith [abs_nonneg (edgeVec Δ 0 0), abs_nonneg (edgeVec Δ 0 1),
            abs_nonneg (edgeVec Δ 1 0), abs_nonneg (edgeVec Δ 1 1),
            abs_nonneg (edgeVec Δ 2 0), abs_nonneg (edgeVec Δ 2 1)]
      have := div_le_div_of_nonneg_right hsub (le_of_lt hDabs)
      linarith
    exact le_trans hdiv hle
  have hae_diff : ∀ r > 0, closedArc Δ p r =ᵐ[volume] openArc Δ p r := by
    intro r hr
    have hsub_open : openArc Δ p r ⊆ closedArc Δ p r := fun θ hθ =>
      ⟨hθ.1, Δ.interior_subset_closedInterior hθ.2⟩
    have hdiff_zero : volume (closedArc Δ p r \ openArc Δ p r) = 0 := by
      have hsub : closedArc Δ p r \ openArc Δ p r ⊆
          ⋃ k : Fin 3, {θ ∈ Set.Ico 0 (2 * Real.pi) | bary Δ p k + r * baryDir Δ (unitVec θ) k = 0} := by
        intro θ ⟨hc, ho⟩
        simp only [closedArc, openArc, Set.mem_ofPred_eq, mem_closedInterior_iff_bary,
          mem_interior_iff_bary] at hc ho
        have hnotall : ¬ ∀ k : Fin 3, 0 < bary Δ (p + r • unitVec θ) k := fun h => ho ⟨hc.1, h⟩
        push Not at hnotall
        rcases hnotall with ⟨k, hk⟩
        refine Set.mem_iUnion.mpr ⟨k, hc.1, ?_⟩
        have hnn := hc.2 k
        rw [bary_add_smul] at hnn hk
        linarith
      refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
      obtain ⟨φ, hφ0, hφ1⟩ := polar_rep (edgeVec_ne_zero Δ k)
      have hnorm_pos : 0 < ‖edgeVec Δ k‖ := norm_pos_iff.mpr (edgeVec_ne_zero Δ k)
      have hval_ne : r * (‖edgeVec Δ k‖ / D) ≠ 0 :=
        mul_ne_zero (ne_of_gt hr) (div_ne_zero (ne_of_gt hnorm_pos) hD)
      let c : ℝ := -(bary Δ p k) / (r * (‖edgeVec Δ k‖ / D))
      have hsubk : {θ ∈ Set.Ico 0 (2 * Real.pi) | bary Δ p k + r * baryDir Δ (unitVec θ) k = 0} ⊆
          {θ : ℝ | Real.sin (θ - φ) = c} := by
        intro θ hθ
        have heq := hθ.2
        dsimp only [baryDir, D] at heq
        rw [cross_unitVec_eq_sin hφ0 hφ1] at heq
        change Real.sin (θ - φ) = c
        dsimp only [c]
        have heq' : r * (‖edgeVec Δ k‖ / D) * Real.sin (θ - φ) = -bary Δ p k := by
          have : r * (‖edgeVec Δ k‖ * Real.sin (θ - φ) / D) =
              r * (‖edgeVec Δ k‖ / D) * Real.sin (θ - φ) := by ring
          linarith
        exact (eq_div_iff hval_ne).mpr (by linarith)
      have hcount : ({θ : ℝ | Real.sin (θ - φ) = c}).Countable := by
        have hsin_pre : {θ : ℝ | Real.sin (θ - φ) = c} ⊆
            (Set.range (fun m : ℤ => φ + Real.arcsin c + (m : ℝ) * (2 * Real.pi))) ∪
            (Set.range (fun m : ℤ => φ + Real.pi - Real.arcsin c + (m : ℝ) * (2 * Real.pi))) := by
          intro θ hθ
          have hc1 : |c| ≤ 1 := by
            rw [← hθ]
            exact Real.abs_sin_le_one _
          have hsin_eq : Real.sin (Real.arcsin c) = Real.sin (θ - φ) := by
            rw [hθ, Real.sin_arcsin (neg_le_of_abs_le hc1) (le_of_abs_le hc1)]
          rw [Real.sin_eq_sin_iff] at hsin_eq
          rcases hsin_eq with ⟨m, hm | hm⟩
          · left; exact ⟨m, by linear_combination -hm⟩
          · right; exact ⟨m, by linear_combination -hm⟩
        exact ((Set.countable_range _).union (Set.countable_range _)).mono hsin_pre
      exact (hcount.mono hsubk).measure_zero volume
    exact MeasureTheory.ae_eq_set.mpr ⟨hdiff_zero, by
      rw [Set.sdiff_eq_empty.mpr hsub_open, measure_empty]⟩
  have hmeas_open : ∀ r : ℝ, MeasurableSet (openArc Δ p r) := by
    intro r
    have heq : openArc Δ p r = Set.Ico 0 (2 * Real.pi) ∩
        ⋂ k : Fin 3, {θ : ℝ | 0 < bary Δ p k + r * baryDir Δ (unitVec θ) k} := by
      ext θ
      simp only [openArc, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        mem_interior_iff_bary, bary_add_smul]
    rw [heq]
    refine measurableSet_Ico.inter (MeasurableSet.iInter fun k => ?_)
    have hcont : Continuous (fun θ : ℝ => bary Δ p k + r * baryDir Δ (unitVec θ) k) := by
      dsimp only [baryDir, cross, unitVec, mk2_zero, mk2_one]
      fun_prop
    exact (isOpen_lt continuous_const hcont).measurableSet
  by_cases hnot : p ∉ Δ.closedInterior
  · have hnot' := hnot
    rw [mem_closedInterior_iff_bary] at hnot'
    push Not at hnot'
    rcases hnot' with ⟨k, hk⟩
    refine ⟨(-bary Δ p k) / M, div_pos (neg_pos.mpr hk) hM_pos, fun r hr hlt => ?_⟩
    refine ⟨hae_diff r hr, hmeas_open r, ?_⟩
    have hemp : openArc Δ p r = ∅ := by
      ext θ
      simp only [openArc, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
        mem_interior_iff_bary]
      intro _ hall
      have hpos := hall k
      rw [bary_add_smul] at hpos
      have hbd := hbaryDir_bound k θ
      have hmul : r * baryDir Δ (unitVec θ) k ≤ r * M :=
        mul_le_mul_of_nonneg_left (le_of_abs_le hbd) (le_of_lt hr)
      have hrM : r * M < -bary Δ p k := (lt_div_iff₀ hM_pos).mp hlt
      linarith
    rw [hemp, measure_empty]
    simp [localAngle, hnot]
  · push Not at hnot
    by_cases hint : p ∈ Δ.interior
    · rw [mem_interior_iff_bary] at hint
      let m := min (bary Δ p 0) (min (bary Δ p 1) (bary Δ p 2))
      have hm_pos : 0 < m := lt_min (hint 0) (lt_min (hint 1) (hint 2))
      refine ⟨m / M, div_pos hm_pos hM_pos, fun r hr hlt => ?_⟩
      refine ⟨hae_diff r hr, hmeas_open r, ?_⟩
      have hfull : openArc Δ p r = Set.Ico 0 (2 * Real.pi) := by
        ext θ
        simp only [openArc, Set.mem_ofPred_eq, and_iff_left_iff_imp, mem_interior_iff_bary]
        intro _ k
        rw [bary_add_smul]
        have hkm : m ≤ bary Δ p k := by
          fin_cases k
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (min_le_left _ _)
          · exact le_trans (min_le_right _ _) (min_le_right _ _)
        have hbd := hbaryDir_bound k θ
        have hmul : -(r * M) ≤ r * baryDir Δ (unitVec θ) k := by
          have := neg_le_of_abs_le hbd
          nlinarith
        have hrM : r * M < m := (lt_div_iff₀ hM_pos).mp hlt
        linarith
      rw [hfull, Real.volume_Ico, sub_zero]
      have hint' : p ∈ Δ.interior := (mem_interior_iff_bary Δ p).mpr hint
      simp [localAngle, hnot, hint']
    · have hnn : ∀ k : Fin 3, 0 ≤ bary Δ p k := (mem_closedInterior_iff_bary Δ p).mp hnot
      have hsum1 := bary_sum Δ p
      rw [Fin.sum_univ_three] at hsum1
      have hpt_iff : ∀ k : Fin 3, p = Δ.points k ↔ bary Δ p k = 1 := by
        intro k
        constructor
        · rintro rfl; simp [bary_point]
        · intro h1
          have h0 : ∀ j : Fin 3, j ≠ k → bary Δ p j = 0 := by
            intro j hj
            match k, j with
            | 0, 0 => exact absurd rfl hj
            | 0, 1 => linarith [hnn 0, hnn 1, hnn 2]
            | 0, 2 => linarith [hnn 0, hnn 1, hnn 2]
            | 1, 0 => linarith [hnn 0, hnn 1, hnn 2]
            | 1, 1 => exact absurd rfl hj
            | 1, 2 => linarith [hnn 0, hnn 1, hnn 2]
            | 2, 0 => linarith [hnn 0, hnn 1, hnn 2]
            | 2, 1 => linarith [hnn 0, hnn 1, hnn 2]
            | 2, 2 => exact absurd rfl hj
          rw [← bary_affineCombination Δ p,
            Finset.affineCombination_eq_linear_combination _ _ _ (bary_sum Δ p), Fin.sum_univ_three]
          match k with
          | 0 => rw [h1, h0 1 (by decide), h0 2 (by decide)]; simp
          | 1 => rw [h1, h0 0 (by decide), h0 2 (by decide)]; simp
          | 2 => rw [h1, h0 0 (by decide), h0 1 (by decide)]; simp
      have hvertex_case : ∀ (k₀ k₁ k₂ : Fin 3),
          k₀ ≠ k₁ → k₁ ≠ k₂ → k₀ ≠ k₂ → p = Δ.points k₀ →
          ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
            closedArc Δ p r =ᵐ[volume] openArc Δ p r ∧
            MeasurableSet (openArc Δ p r) ∧
            volume (openArc Δ p r) = ENNReal.ofReal (triAngle Δ k₀) := by
        intro k₀ k₁ k₂ h01 h12 h02 hp
        refine ⟨1 / M, div_pos one_pos hM_pos, fun r hr hlt => ?_⟩
        refine ⟨hae_diff r hr, hmeas_open r, ?_⟩
        have hb0 : bary Δ p k₀ = 1 := (hpt_iff k₀).mp hp
        have hb1 : bary Δ p k₁ = 0 := by rw [hp, bary_point]; simp [h01.symm]
        have hb2 : bary Δ p k₂ = 0 := by rw [hp, bary_point]; simp [h02.symm]
        have hopen_eq : openArc Δ p r =
            {θ ∈ Set.Ico 0 (2 * Real.pi) |
              0 < baryDir Δ (unitVec θ) k₁ ∧ 0 < baryDir Δ (unitVec θ) k₂} := by
          ext θ
          simp only [openArc, Set.mem_ofPred_eq, mem_interior_iff_bary, bary_add_smul]
          refine and_congr_right fun _ => ?_
          constructor
          · intro hall
            have h1 := hall k₁
            have h2 := hall k₂
            rw [hb1, zero_add] at h1
            rw [hb2, zero_add] at h2
            exact ⟨(mul_pos_iff_of_pos_left hr).mp h1, (mul_pos_iff_of_pos_left hr).mp h2⟩
          · rintro ⟨h1, h2⟩ k
            have hcases : k = k₀ ∨ k = k₁ ∨ k = k₂ := by
              fin_cases k₀ <;> fin_cases k₁ <;> fin_cases k₂ <;> fin_cases k <;>
                simp at h01 h12 h02 ⊢
            rcases hcases with rfl | rfl | rfl
            · rw [hb0]
              have hbd := hbaryDir_bound k θ
              have hrM : r * M < 1 := (lt_div_iff₀ hM_pos).mp hlt
              have hneg := neg_le_of_abs_le hbd
              have hmul : -(r * M) ≤ r * baryDir Δ (unitVec θ) k := by nlinarith
              linarith
            · rw [hb1, zero_add]; exact mul_pos hr h1
            · rw [hb2, zero_add]; exact mul_pos hr h2
        rw [hopen_eq]
        have hwedge_all : ∀ (u₁ u₂ : ℝ²),
            (cross u₁ u₂ = D ∧
              (∀ θ, (0 < baryDir Δ (unitVec θ) k₁ ∧ 0 < baryDir Δ (unitVec θ) k₂) ↔
                (0 < cross u₁ (unitVec θ) / D ∧ 0 < cross (unitVec θ) u₂ / D))) →
            InnerProductGeometry.angle u₁ u₂ = triAngle Δ k₀ →
            volume {θ ∈ Set.Ico 0 (2 * Real.pi) |
              0 < baryDir Δ (unitVec θ) k₁ ∧ 0 < baryDir Δ (unitVec θ) k₂} =
              ENNReal.ofReal (triAngle Δ k₀) := by
          intro u₁ u₂ ⟨hcrD, hiff⟩ hang
          rcases lt_or_gt_of_ne hD with hDneg | hDpos
          · have hcr_pos : 0 < cross u₂ u₁ := by
              have : cross u₂ u₁ = -cross u₁ u₂ := by simp [cross]; ring
              linarith
            have hset' : {θ ∈ Set.Ico 0 (2 * Real.pi) |
                0 < baryDir Δ (unitVec θ) k₁ ∧ 0 < baryDir Δ (unitVec θ) k₂} =
                {θ ∈ Set.Ico 0 (2 * Real.pi) |
                  0 < cross u₂ (unitVec θ) ∧ 0 < cross (unitVec θ) u₁} := by
              ext θ
              simp only [Set.mem_ofPred_eq]
              refine and_congr_right fun _ => ?_
              rw [hiff]
              have h1 : 0 < cross u₁ (unitVec θ) / D ↔ 0 < cross (unitVec θ) u₁ := by
                rw [div_pos_iff_neg hDneg]
                have : cross (unitVec θ) u₁ = -cross u₁ (unitVec θ) := by simp [cross]; ring
                constructor <;> intro h <;> linarith
              have h2 : 0 < cross (unitVec θ) u₂ / D ↔ 0 < cross u₂ (unitVec θ) := by
                rw [div_pos_iff_neg hDneg]
                have : cross u₂ (unitVec θ) = -cross (unitVec θ) u₂ := by simp [cross]; ring
                constructor <;> intro h <;> linarith
              rw [h1, h2, and_comm]
            rw [hset', volume_wedge hcr_pos, InnerProductGeometry.angle_comm, hang]
          · have hcr_pos : 0 < cross u₁ u₂ := hcrD.symm ▸ hDpos
            have hset' : {θ ∈ Set.Ico 0 (2 * Real.pi) |
                0 < baryDir Δ (unitVec θ) k₁ ∧ 0 < baryDir Δ (unitVec θ) k₂} =
                {θ ∈ Set.Ico 0 (2 * Real.pi) |
                  0 < cross u₁ (unitVec θ) ∧ 0 < cross (unitVec θ) u₂} := by
              ext θ
              simp only [Set.mem_ofPred_eq]
              refine and_congr_right fun _ => ?_
              rw [hiff, div_pos_iff_of_pos_right hDpos, div_pos_iff_of_pos_right hDpos]
            rw [hset', volume_wedge hcr_pos, hang]
        fin_cases k₀
        · refine hwedge_all (Δ.points 1 - Δ.points 0) (Δ.points 2 - Δ.points 0) ⟨rfl, fun θ => ?_⟩ rfl
          fin_cases k₁ <;> fin_cases k₂ <;> simp at h01 h12 h02 ⊢
          · rw [and_comm]
            refine and_congr ?_ ?_
            · rfl
            · have : cross (edgeVec Δ 1) (unitVec θ) = cross (unitVec θ) (Δ.points 2 - Δ.points 0) := by
                simp [edgeVec, cross]; ring
              dsimp [baryDir, D]; rw [this]
          · refine and_congr ?_ ?_
            · rfl
            · have : cross (edgeVec Δ 1) (unitVec θ) = cross (unitVec θ) (Δ.points 2 - Δ.points 0) := by
                simp [edgeVec, cross]; ring
              dsimp [baryDir, D]; rw [this]
        · refine hwedge_all (Δ.points 2 - Δ.points 1) (Δ.points 0 - Δ.points 1) ⟨?_, fun θ => ?_⟩ rfl
          · simp only [D, cross, PiLp.sub_apply]; ring
          · fin_cases k₁ <;> fin_cases k₂ <;> simp at h01 h12 h02 ⊢
            · refine and_congr ?_ ?_
              · rfl
              · have : cross (edgeVec Δ 2) (unitVec θ) = cross (unitVec θ) (Δ.points 0 - Δ.points 1) := by
                  simp [edgeVec, cross]; ring
                dsimp [baryDir, D]; rw [this]
            · rw [and_comm]
              refine and_congr ?_ ?_
              · rfl
              · have : cross (edgeVec Δ 2) (unitVec θ) = cross (unitVec θ) (Δ.points 0 - Δ.points 1) := by
                  simp [edgeVec, cross]; ring
                dsimp [baryDir, D]; rw [this]
        · refine hwedge_all (Δ.points 0 - Δ.points 2) (Δ.points 1 - Δ.points 2) ⟨?_, fun θ => ?_⟩ rfl
          · simp only [D, cross, PiLp.sub_apply]; ring
          · fin_cases k₁ <;> fin_cases k₂ <;> simp at h01 h12 h02 ⊢
            · rw [and_comm]
              refine and_congr ?_ ?_
              · rfl
              · have : cross (edgeVec Δ 0) (unitVec θ) = cross (unitVec θ) (Δ.points 1 - Δ.points 2) := by
                  simp [edgeVec, cross]; ring
                dsimp [baryDir, D]; rw [this]
            · refine and_congr ?_ ?_
              · rfl
              · have : cross (edgeVec Δ 0) (unitVec θ) = cross (unitVec θ) (Δ.points 1 - Δ.points 2) := by
                  simp [edgeVec, cross]; ring
                dsimp [baryDir, D]; rw [this]
      by_cases hp0 : p = Δ.points 0
      · obtain ⟨r₀, hr₀, h⟩ := hvertex_case 0 1 2 (by decide) (by decide) (by decide) hp0
        have hloc : localAngle Δ p = triAngle Δ 0 := by
          unfold localAngle; rw [if_neg (not_not.mpr hnot), if_neg hint, if_pos hp0]
        refine ⟨r₀, hr₀, fun r hr hlt => ?_⟩
        rw [hloc]; exact h r hr hlt
      · by_cases hp1 : p = Δ.points 1
        · obtain ⟨r₀, hr₀, h⟩ := hvertex_case 1 2 0 (by decide) (by decide) (by decide) hp1
          have hloc : localAngle Δ p = triAngle Δ 1 := by
            unfold localAngle; rw [if_neg (not_not.mpr hnot), if_neg hint, if_neg hp0, if_pos hp1]
          refine ⟨r₀, hr₀, fun r hr hlt => ?_⟩
          rw [hloc]; exact h r hr hlt
        · by_cases hp2 : p = Δ.points 2
          · obtain ⟨r₀, hr₀, h⟩ := hvertex_case 2 0 1 (by decide) (by decide) (by decide) hp2
            have hloc : localAngle Δ p = triAngle Δ 2 := by
              unfold localAngle
              rw [if_neg (not_not.mpr hnot), if_neg hint, if_neg hp0, if_neg hp1, if_pos hp2]
            refine ⟨r₀, hr₀, fun r hr hlt => ?_⟩
            rw [hloc]; exact h r hr hlt
          · have hlt1 : ∀ k : Fin 3, bary Δ p k < 1 := by
              intro k
              have hle : bary Δ p k ≤ 1 := by
                match k with
                | 0 => linarith [hnn 0, hnn 1, hnn 2]
                | 1 => linarith [hnn 0, hnn 1, hnn 2]
                | 2 => linarith [hnn 0, hnn 1, hnn 2]
              refine lt_of_le_of_ne hle fun h1 => ?_
              have hp := (hpt_iff k).mpr h1
              match k with
              | 0 => exact hp0 hp
              | 1 => exact hp1 hp
              | 2 => exact hp2 hp
            have hex0 : ∃ k₀ : Fin 3, bary Δ p k₀ = 0 := by
              by_contra hall
              push Not at hall
              apply hint
              rw [mem_interior_iff_bary]
              exact fun k => lt_of_le_of_ne (hnn k) (Ne.symm (hall k))
            rcases hex0 with ⟨k₀, hk₀⟩
            have hother_pos : ∀ k : Fin 3, k ≠ k₀ → 0 < bary Δ p k := by
              intro k hk
              refine lt_of_le_of_ne (hnn k) ?_
              intro h0
              have hthird : ∃ k' : Fin 3, k' ≠ k₀ ∧ k' ≠ k := by
                rcases fin3_cases k₀ with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl
                · exact absurd rfl hk
                · exact ⟨2, by decide, by decide⟩
                · exact ⟨1, by decide, by decide⟩
                · exact ⟨2, by decide, by decide⟩
                · exact absurd rfl hk
                · exact ⟨0, by decide, by decide⟩
                · exact ⟨1, by decide, by decide⟩
                · exact ⟨0, by decide, by decide⟩
                · exact absurd rfl hk
              rcases hthird with ⟨k', hk'0, hk'k⟩
              have hperm := fin3_sum_perm (bary Δ p) hk.symm hk'0.symm hk'k.symm
              have h1 : bary Δ p k' = 1 := by linarith
              exact absurd h1 (ne_of_lt (hlt1 k'))
            have hother_min : ∃ m > 0, ∀ k : Fin 3, k ≠ k₀ → m ≤ bary Δ p k := by
              fin_cases k₀
              · refine ⟨min (bary Δ p 1) (bary Δ p 2),
                  lt_min (hother_pos 1 (by decide)) (hother_pos 2 (by decide)), fun k hk => ?_⟩
                fin_cases k
                · exact absurd rfl hk
                · exact min_le_left _ _
                · exact min_le_right _ _
              · refine ⟨min (bary Δ p 0) (bary Δ p 2),
                  lt_min (hother_pos 0 (by decide)) (hother_pos 2 (by decide)), fun k hk => ?_⟩
                fin_cases k
                · exact min_le_left _ _
                · exact absurd rfl hk
                · exact min_le_right _ _
              · refine ⟨min (bary Δ p 0) (bary Δ p 1),
                  lt_min (hother_pos 0 (by decide)) (hother_pos 1 (by decide)), fun k hk => ?_⟩
                fin_cases k
                · exact min_le_left _ _
                · exact min_le_right _ _
                · exact absurd rfl hk
            rcases hother_min with ⟨m, hm_pos, hm_le⟩
            refine ⟨m / M, div_pos hm_pos hM_pos, fun r hr hlt => ?_⟩
            refine ⟨hae_diff r hr, hmeas_open r, ?_⟩
            have hopen_eq : openArc Δ p r =
                {θ ∈ Set.Ico 0 (2 * Real.pi) | 0 < baryDir Δ (unitVec θ) k₀} := by
              ext θ
              simp only [openArc, Set.mem_ofPred_eq, mem_interior_iff_bary, bary_add_smul]
              refine and_congr_right fun _ => ?_
              constructor
              · intro hall
                have h0 := hall k₀
                rw [hk₀, zero_add] at h0
                exact (mul_pos_iff_of_pos_left hr).mp h0
              · intro hpos k
                by_cases hk : k = k₀
                · subst hk; rw [hk₀, zero_add]; exact mul_pos hr hpos
                · have hbd := hbaryDir_bound k θ
                  have hrM : r * M < m := (lt_div_iff₀ hM_pos).mp hlt
                  have hkm := hm_le k hk
                  have := neg_le_of_abs_le hbd
                  nlinarith
            rw [hopen_eq]
            have hlocal : localAngle Δ p = Real.pi := by
              simp [localAngle, hnot, hint, hp0, hp1, hp2]
            rw [hlocal]
            let w : ℝ² := if 0 < D then edgeVec Δ k₀ else -(edgeVec Δ k₀)
            have hw_ne : w ≠ 0 := by
              dsimp [w]
              split_ifs
              · exact edgeVec_ne_zero Δ k₀
              · exact neg_ne_zero.mpr (edgeVec_ne_zero Δ k₀)
            have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
            obtain ⟨φ, hφ0, hφ1⟩ := polar_rep hw_ne
            have hset' : {θ ∈ Set.Ico 0 (2 * Real.pi) | 0 < baryDir Δ (unitVec θ) k₀} =
                {θ ∈ Set.Ico 0 (2 * Real.pi) | 0 < Real.sin (θ - φ)} := by
              ext θ
              simp only [Set.mem_ofPred_eq]
              refine and_congr_right fun _ => ?_
              dsimp only [baryDir, D]
              rcases lt_or_gt_of_ne hD with hDneg | hDpos
              · rw [div_pos_iff_neg hDneg]
                have hcr : cross (edgeVec Δ k₀) (unitVec θ) = -(‖w‖ * Real.sin (θ - φ)) := by
                  have hw' : w = -(edgeVec Δ k₀) := if_neg (not_lt.mpr (le_of_lt hDneg))
                  have hswap : cross (edgeVec Δ k₀) (unitVec θ) = -cross w (unitVec θ) := by
                    rw [hw']; simp [cross]; ring
                  rw [hswap, cross_unitVec_eq_sin hφ0 hφ1]
                rw [hcr, neg_lt_zero]
                exact mul_pos_iff_of_pos_left hwn
              · rw [div_pos_iff_of_pos_right hDpos]
                have hw' : w = edgeVec Δ k₀ := if_pos hDpos
                rw [← hw', cross_unitVec_eq_sin hφ0 hφ1]
                exact mul_pos_iff_of_pos_left hwn
            rw [hset', volume_sin_pos φ]

private lemma sum_localAngle_eq {n : ℕ} {T : Triangle ℝ ℝ²} {Ts : Fin n → Triangle ℝ ℝ²}
    (hdisj : Pairwise (fun i j => Disjoint (Ts i).interior (Ts j).interior))
    (hunion : ⋃ i, (Ts i).closedInterior = T.closedInterior) (p : ℝ²) :
    ∑ i : Fin n, localAngle (Ts i) p = localAngle T p := by
  obtain ⟨rT, hrT_pos, hrT⟩ := exists_radius_arc T p
  have hTi : ∀ i : Fin n, ∃ r > 0, ∀ r', 0 < r' → r' < r →
      closedArc (Ts i) p r' =ᵐ[volume] openArc (Ts i) p r' ∧
      MeasurableSet (openArc (Ts i) p r') ∧
      volume (openArc (Ts i) p r') = ENNReal.ofReal (localAngle (Ts i) p) :=
    fun i => exists_radius_arc (Ts i) p
  choose rI hrI_pos hrI using hTi
  let rmin : ℝ := (insert rT (Finset.univ.image rI)).inf' (Finset.insert_nonempty rT _) id
  have hrmin_pos : 0 < rmin := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, id_eq] at hx ⊢
    rcases hx with rfl | ⟨i, rfl⟩
    · exact hrT_pos
    · exact hrI_pos i
  let r : ℝ := rmin / 2
  have hr_pos : 0 < r := half_pos hrmin_pos
  have hr_lt_T : r < rT := by
    have hle : rmin ≤ rT := Finset.inf'_le id (Finset.mem_insert_self rT _)
    dsimp only [r]
    linarith
  have hr_lt_I : ∀ i : Fin n, r < rI i := by
    intro i
    have hle : rmin ≤ rI i := Finset.inf'_le id
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rI (Finset.mem_univ i)))
    dsimp only [r]
    linarith
  obtain ⟨haeT, -, hvolT⟩ := hrT r hr_pos hr_lt_T
  have haeI : ∀ i : Fin n, closedArc (Ts i) p r =ᵐ[volume] openArc (Ts i) p r :=
    fun i => (hrI i r hr_pos (hr_lt_I i)).1
  have hmeasI : ∀ i : Fin n, MeasurableSet (openArc (Ts i) p r) :=
    fun i => (hrI i r hr_pos (hr_lt_I i)).2.1
  have hvolI : ∀ i : Fin n, volume (openArc (Ts i) p r) = ENNReal.ofReal (localAngle (Ts i) p) :=
    fun i => (hrI i r hr_pos (hr_lt_I i)).2.2
  have hunion_arc : (⋃ i ∈ (Finset.univ : Finset (Fin n)), closedArc (Ts i) p r) =
      closedArc T p r := by
    ext θ
    simp only [closedArc, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hθ, hx⟩
      refine ⟨hθ, ?_⟩
      rw [← hunion]
      exact Set.mem_iUnion.mpr ⟨i, hx⟩
    · rintro ⟨hθ, hx⟩
      rw [← hunion] at hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      exact ⟨i, hθ, hi⟩
  have hae_union : (⋃ i ∈ (Finset.univ : Finset (Fin n)), closedArc (Ts i) p r) =ᵐ[volume]
      (⋃ i ∈ (Finset.univ : Finset (Fin n)), openArc (Ts i) p r) := by
    have hsub1 : ∀ i, closedArc (Ts i) p r =ᵐ[volume] openArc (Ts i) p r := haeI
    exact Filter.EventuallyEq.countable_bUnion (Finset.countable_toSet Finset.univ) fun i _ => hsub1 i
  have hdisj_arc : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (fun i => openArc (Ts i) p r) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro θ hi hj
    exact Set.disjoint_left.mp (hdisj hij) hi.2 hj.2
  have hvol_eq : ∑ i : Fin n, volume (openArc (Ts i) p r) = volume (openArc T p r) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj_arc (fun i _ => hmeasI i),
      ← MeasureTheory.measure_congr hae_union, hunion_arc, MeasureTheory.measure_congr haeT]
  simp_rw [hvolI] at hvol_eq
  rw [hvolT, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => localAngle_nonneg (Ts i) p)] at hvol_eq
  exact (ENNReal.ofReal_eq_ofReal_iff
    (Finset.sum_nonneg fun i _ => localAngle_nonneg (Ts i) p)
    (localAngle_nonneg T p)).mp hvol_eq


noncomputable abbrev vertexAngles (T : Triangle ℝ ℝ²) : Fin 3 → ℝ :=
  ![∠ (T.points 2) (T.points 0) (T.points 1),
    ∠ (T.points 0) (T.points 1) (T.points 2),
    ∠ (T.points 1) (T.points 2) (T.points 0)]

private lemma vertexAngles_eq (T : Triangle ℝ ℝ²) : vertexAngles T = triAngle T := by
  funext k
  fin_cases k <;> exact EuclideanGeometry.angle_comm _ _ _

theorem vertexAngles_pos (T : Triangle ℝ ℝ²) (k : Fin 3) : 0 < vertexAngles T k := by
  rw [vertexAngles_eq]
  exact triAngle_pos T k

theorem sum_vertexAngles (T : Triangle ℝ ℝ²) : ∑ k, vertexAngles T k = Real.pi := by
  rw [vertexAngles_eq, Fin.sum_univ_three]
  exact triAngle_sum T

theorem exists_corner_multiplicities {n : ℕ} {T : Triangle ℝ ℝ²} {Ts : Fin n → Triangle ℝ ℝ²}
    (iZero : Fin n) (hsim : ∀ i j, (Ts i).points ∼ (Ts j).points)
    (hdisj : Pairwise fun i j => Disjoint (Ts i).interior (Ts j).interior)
    (hunion : ⋃ i, (Ts i).closedInterior = T.closedInterior) :
    ∃ C : Fin 3 → Fin 3 → ℕ, ∀ j,
      ∑ k, (C j k : ℝ) * vertexAngles (Ts iZero) k = vertexAngles T j := by
  let θ : Fin 3 → ℝ := triAngle (Ts iZero)
  have hθ_eq : ∀ (i : Fin n) (k : Fin 3), triAngle (Ts i) k = θ k := by
    intro i k
    have hs := hsim i iZero
    have hpts_i : (Ts i).points = ![(Ts i).points 0, (Ts i).points 1, (Ts i).points 2] := by
      ext m; fin_cases m <;> rfl
    have hpts_0 : (Ts iZero).points =
        ![(Ts iZero).points 0, (Ts iZero).points 1, (Ts iZero).points 2] := by
      ext m; fin_cases m <;> rfl
    rw [hpts_i, hpts_0] at hs
    obtain ⟨ha1, ha2, ha0⟩ := hs.angle_eq_all
    fin_cases k
    · dsimp [triAngle, θ]
      rw [EuclideanGeometry.angle_comm ((Ts i).points 1),
        EuclideanGeometry.angle_comm ((Ts iZero).points 1)]
      exact ha0
    · dsimp [triAngle, θ]
      rw [EuclideanGeometry.angle_comm ((Ts i).points 2),
        EuclideanGeometry.angle_comm ((Ts iZero).points 2)]
      exact ha1
    · dsimp [triAngle, θ]
      rw [EuclideanGeometry.angle_comm ((Ts i).points 0),
        EuclideanGeometry.angle_comm ((Ts iZero).points 0)]
      exact ha2
  have hθ_pos : ∀ k : Fin 3, 0 < θ k := fun k => triAngle_pos (Ts iZero) k

  let vCount (p : ℝ²) (k : Fin 3) : ℕ := (Finset.univ.filter fun i : Fin n => (Ts i).points k = p).card
  let eCount (p : ℝ²) : ℕ :=
    (Finset.univ.filter fun i : Fin n =>
      p ∈ (Ts i).closedInterior ∧ p ∉ (Ts i).interior ∧ ∀ k : Fin 3, (Ts i).points k ≠ p).card
  let iCount (p : ℝ²) : ℕ := (Finset.univ.filter fun i : Fin n => p ∈ (Ts i).interior).card
  have hlocal_decomp : ∀ p : ℝ²,
      (∑ k : Fin 3, (vCount p k : ℝ) * θ k) + (eCount p : ℝ) * Real.pi +
        2 * (iCount p : ℝ) * Real.pi = localAngle T p := by
    intro p
    rw [← sum_localAngle_eq hdisj hunion p]
    have hterm : ∀ i : Fin n,
        localAngle (Ts i) p =
          (∑ k : Fin 3, if (Ts i).points k = p then θ k else 0) +
          (if p ∈ (Ts i).closedInterior ∧ p ∉ (Ts i).interior ∧ ∀ k : Fin 3, (Ts i).points k ≠ p
            then Real.pi else 0) +
          (if p ∈ (Ts i).interior then 2 * Real.pi else 0) := by
      intro i
      have hinj := (Ts i).independent.injective
      have h01 : (Ts i).points 0 ≠ (Ts i).points 1 := hinj.ne (by decide)
      have h02 : (Ts i).points 0 ≠ (Ts i).points 2 := hinj.ne (by decide)
      have h12 : (Ts i).points 1 ≠ (Ts i).points 2 := hinj.ne (by decide)
      have hpt_not_int : ∀ k : Fin 3, (Ts i).points k ∉ (Ts i).interior := by
        intro k hk
        rw [mem_interior_iff_bary] at hk
        have hother : ∃ j : Fin 3, j ≠ k := by
          fin_cases k
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
        rcases hother with ⟨j, hj⟩
        have hpos := hk j
        rw [bary_point] at hpos
        simp [hj] at hpos
      rw [Fin.sum_univ_three]
      unfold localAngle
      by_cases hcl : p ∈ (Ts i).closedInterior
      · by_cases hint : p ∈ (Ts i).interior
        · have hne : ∀ k : Fin 3, (Ts i).points k ≠ p := fun k hk => hpt_not_int k (hk.symm ▸ hint)
          simp [hcl, hint, hne 0, hne 1, hne 2]
        · by_cases hp0 : p = (Ts i).points 0
          · subst hp0
            simp [hcl, hint, h01.symm, h02.symm, hθ_eq i 0]
          · by_cases hp1 : p = (Ts i).points 1
            · subst hp1
              simp [hcl, hint, h01, h01.symm, h12.symm, hθ_eq i 1]
            · by_cases hp2 : p = (Ts i).points 2
              · subst hp2
                simp [hcl, hint, h02, h02.symm, h12, h12.symm, hθ_eq i 2]
              · have hall : ∀ k : Fin 3, (Ts i).points k ≠ p := by
                  intro k; fin_cases k <;> exact Ne.symm ‹_›
                simp [hcl, hint, hp0, hp1, hp2, Ne.symm hp0, Ne.symm hp1, Ne.symm hp2, hall]
      · have hint : p ∉ (Ts i).interior := fun h => hcl ((Ts i).interior_subset_closedInterior h)
        have hne : ∀ k : Fin 3, (Ts i).points k ≠ p := fun k hk =>
          hcl (hk ▸ (Ts i).point_mem_closedInterior k)
        simp [hcl, hint, hne 0, hne 1, hne 2]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [vCount, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul]
      · simp only [eCount, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul]
    · simp only [iCount, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      ring
  have hT_local_corner : ∀ j : Fin 3, localAngle T (T.points j) = triAngle T j := by
    intro j
    have hinj := T.independent.injective
    have hpt_not_int : T.points j ∉ T.interior := by
      rw [mem_interior_iff_bary]
      intro hall
      have hother : ∃ k : Fin 3, k ≠ j := by
        fin_cases j
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      rcases hother with ⟨k, hk⟩
      have := hall k
      rw [bary_point] at this
      simp [hk] at this
    unfold localAngle
    have hcl := T.point_mem_closedInterior j
    rcases fin3_cases j with rfl | rfl | rfl
    · simp [hcl, hpt_not_int]
    · simp [hcl, hpt_not_int, hinj.ne (by decide : (1 : Fin 3) ≠ 0)]
    · simp [hcl, hpt_not_int, hinj.ne (by decide : (2 : Fin 3) ≠ 0),
        hinj.ne (by decide : (2 : Fin 3) ≠ 1)]
  have hcorner_eq : ∀ j : Fin 3,
      eCount (T.points j) = 0 ∧ iCount (T.points j) = 0 ∧
      ∑ k : Fin 3, (vCount (T.points j) k : ℝ) * θ k = triAngle T j := by
    intro j
    have hd := hlocal_decomp (T.points j)
    rw [hT_local_corner j] at hd
    have hlt := triAngle_lt_pi T j
    have hsum_nn : 0 ≤ ∑ k : Fin 3, (vCount (T.points j) k : ℝ) * θ k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hθ_pos k))
    have he0 : eCount (T.points j) = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ (eCount (T.points j) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      have hi_nn : 0 ≤ 2 * (iCount (T.points j) : ℝ) * Real.pi := by positivity
      nlinarith [Real.pi_pos]
    have hi0 : iCount (T.points j) = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ (iCount (T.points j) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      have he_nn : 0 ≤ (eCount (T.points j) : ℝ) * Real.pi := by positivity
      nlinarith [Real.pi_pos]
    rw [he0, hi0] at hd
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero] at hd
    exact ⟨he0, hi0, hd⟩


  exact ⟨fun j k => vCount (T.points j) k, fun j => by
    simpa only [vertexAngles_eq] using (hcorner_eq j).2.2⟩

#print axioms exists_corner_multiplicities

end Kako.Geometry.Unit06.AngleRigidity

/-! Independence and the common total force the angle count matrix to be a permutation. -/

namespace Kako.Geometry.Unit06.AngleRigidity

/-- A family of three independent angles expressed as nonnegative integer sums of a
second family with the same total and positive entries in the first family is a rearrangement. -/
theorem angle_permutation_of_counts (a b : Fin 3 → ℝ) (C : Fin 3 → Fin 3 → ℕ)
    (ha : LinearIndependent ℤ a) (hap : ∀ j, 0 < a j)
    (hsum : ∑ j, a j = ∑ k, b k)
    (hrow : ∀ j, ∑ k, (C j k : ℝ) * b k = a j) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ j, a j = b (σ j) := by
  classical
  have hspan : Submodule.span ℚ (Set.range a) ≤ Submodule.span ℚ (Set.range b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [← hrow]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hk : b k ∈ Submodule.span ℚ (Set.range b) :=
      Submodule.subset_span (Set.mem_range_self k)
    simpa only [Submodule.mem_toAddSubmonoid, nsmul_eq_mul] using
      (Submodule.span ℚ (Set.range b)).nsmul_mem hk (C j k)
  have haQ : LinearIndependent ℚ a := (LinearIndependent.iff_fractionRing ℤ ℚ).mp ha
  let : Module.Finite ℚ (Submodule.span ℚ (Set.range b)) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range b)
  have hbQ : LinearIndependent ℚ b := linearIndependent_iff_card_le_finrank_span.mpr
    ((linearIndependent_iff_card_le_finrank_span.mp haQ).trans (Submodule.finrank_mono hspan))
  have hb : LinearIndependent ℤ b := (LinearIndependent.iff_fractionRing ℤ ℚ).mpr hbQ
  have hweighted : ∑ k, (∑ j, (C j k : ℝ)) * b k = ∑ k, b k := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simpa only [hrow] using hsum
  have hcol (k : Fin 3) : ∑ j, C j k = 1 := by
    have h := Fintype.linearIndependent_iffₛ.mp hb
      (fun l => ((∑ j, C j l : ℕ) : ℤ)) (fun _ => (1 : ℤ))
      (by simpa [zsmul_eq_mul] using hweighted) k
    exact_mod_cast h
  have hnonempty (j : Fin 3) : ∃ k, 0 < C j k := by
    by_contra! h
    have hzero : ∀ k, C j k = 0 := fun k => Nat.eq_zero_of_le_zero (h k)
    exact (ne_of_gt (hap j)) (by simpa [hzero] using (hrow j).symm)
  choose f hf using hnonempty
  have huniq (k i j : Fin 3) (hi : 0 < C i k) (hj : 0 < C j k) : i = j := by
    have hone := hcol k
    rw [Fin.sum_univ_three] at hone
    have hcases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hcases i with rfl | rfl | rfl <;>
      rcases hcases j with rfl | rfl | rfl <;> first | rfl | omega
  have hinj : Function.Injective f := by
    intro i j hij
    exact huniq (f j) i j (hij ▸ hf i) (hf j)
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  have hpos (j) : 0 < C j (σ j) := hf j
  have hone (j) : C j (σ j) = 1 := by
    have hle : C j (σ j) ≤ ∑ l, C l (σ j) :=
      Finset.single_le_sum (fun l _ => Nat.zero_le (C l (σ j))) (Finset.mem_univ j)
    rw [hcol] at hle
    exact Nat.le_antisymm hle (hpos j)
  have hoff (j k) (hne : k ≠ σ j) : C j k = 0 := by
    obtain ⟨i, rfl⟩ := σ.surjective k
    by_contra hn
    exact hne (congrArg σ (huniq (σ i) i j (hpos i) (Nat.pos_of_ne_zero hn)))
  refine ⟨σ, fun j => ?_⟩
  rw [← hrow j, Finset.sum_eq_single (σ j)]
  · simp [hone]
  · exact fun k _ h => by simp [hoff j k h]
  · simp

#print axioms angle_permutation_of_counts

end Kako.Geometry.Unit06.AngleRigidity

/-! Similarity and a common scale for a triangle tiled by congruent triangles. -/

namespace Kako.Geometry.Unit06.AngleRigidity

open Affine
open scoped EuclideanGeometry Congruent Similar

private lemma angle_at_vertex (T : Triangle ℝ ℝ²) (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∠ (T.points a) (T.points b) (T.points c) = vertexAngles T b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact (hab rfl).elim | exact (hac rfl).elim | exact (hbc rfl).elim
          | rfl | exact EuclideanGeometry.angle_comm _ _ _

private theorem similar_of_vertex_angle_permutation (T S : Triangle ℝ ℝ²)
    (σ : Equiv.Perm (Fin 3)) (h : ∀ j, vertexAngles T j = vertexAngles S (σ j)) :
    T.points ∼ S.points ∘ σ := by
  have heq (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      ∠ (T.points a) (T.points b) (T.points c) =
        ∠ (S.points (σ a)) (S.points (σ b)) (S.points (σ c)) := by
    rw [angle_at_vertex T a b c hab hac hbc,
      angle_at_vertex S _ _ _ (σ.injective.ne hab) (σ.injective.ne hac) (σ.injective.ne hbc), h]
  have hnc : ¬ Collinear ℝ {T.points 0, T.points 1, T.points 2} :=
    (affineIndependent_iff_not_collinear_of_ne (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)).mp T.independent
  have hsim := EuclideanGeometry.similar_of_angle_angle hnc
    (heq 0 1 2 (by decide) (by decide) (by decide))
    (heq 1 2 0 (by decide) (by decide) (by decide))
  have hvec (v : Fin 3 → ℝ²) : ![v 0, v 1, v 2] = v := by
    funext j
    fin_cases j <;> rfl
  rw [← hvec T.points, ← hvec (S.points ∘ σ)]
  exact hsim

/-- The reference tile can be chosen arbitrarily. Congruence transmits its ordered
distance table to the whole tiling, preserving the positive scale. -/
theorem common_scale_of_congruent_tiling {n : ℕ} {T : Triangle ℝ ℝ²}
    {Ts : Fin n → Triangle ℝ ℝ²}
    (hT : LinearIndependent ℤ ![∠ (T.points 0) (T.points 1) (T.points 2),
      ∠ (T.points 1) (T.points 2) (T.points 0), ∠ (T.points 2) (T.points 0) (T.points 1)])
    (hcong : ∀ i j, (Ts i).points ≅ (Ts j).points)
    (hdisj : Pairwise fun i j => Disjoint (Ts i).interior (Ts j).interior)
    (hunion : ⋃ i, (Ts i).closedInterior = T.closedInterior) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, ∃ σ : Equiv.Perm (Fin 3), ∀ j k,
      dist (T.points j) (T.points k) = t * dist ((Ts i).points (σ j)) ((Ts i).points (σ k)) := by
  classical
  by_cases hn : Nonempty (Fin n)
  · let ref : Fin n := Classical.choice hn
    have horder : vertexAngles T ∘ finRotate 3 =
        ![∠ (T.points 0) (T.points 1) (T.points 2), ∠ (T.points 1) (T.points 2) (T.points 0),
          ∠ (T.points 2) (T.points 0) (T.points 1)] := by
      funext j
      fin_cases j <;> rfl
    have hind : LinearIndependent ℤ (vertexAngles T) :=
      (linearIndependent_equiv' (finRotate 3) horder).mp hT
    obtain ⟨C, hrow⟩ := exists_corner_multiplicities ref
      (fun i j => (hcong i j).similar) hdisj hunion
    obtain ⟨σ, hσ⟩ := angle_permutation_of_counts _ _ C hind (vertexAngles_pos T)
      ((sum_vertexAngles T).trans (sum_vertexAngles (Ts ref)).symm) hrow
    obtain ⟨t, ht, hr⟩ :=
      similar_iff_exists_pos_dist_eq.mp (similar_of_vertex_angle_permutation T (Ts ref) σ hσ)
    refine ⟨t, ht, fun i => ⟨σ, fun j k => ?_⟩⟩
    exact (hr j k).trans (congrArg (t * ·) ((hcong ref i).dist_eq (σ j) (σ k)))
  · exact ⟨1, zero_lt_one, fun i => (hn ⟨i⟩).elim⟩

#print axioms common_scale_of_congruent_tiling

end Kako.Geometry.Unit06.AngleRigidity

namespace Kako.Geometry.Unit06

open Affine MeasureTheory Set
open scoped ENNReal InnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

private theorem plane_finrank : Module.finrank ℝ 𝔼 = 2 := by
  simp

private noncomputable def triangleAreaBasis (T : Triangle ℝ 𝔼) : AffineBasis (Fin 3) ℝ 𝔼 :=
  ⟨T.points, T.independent, T.span_eq_top plane_finrank⟩

/-- The simplex interior agrees with the topological interior in the plane. -/
theorem triangle_interior_eq_topological (T : Triangle ℝ 𝔼) :
    T.interior = interior T.closedInterior := by
  let b := triangleAreaBasis T
  rw [← T.convexHull_eq_closedInterior]
  change T.interior = interior (convexHull ℝ (range b))
  rw [b.interior_convexHull]
  ext x
  change x ∈ T.interior ↔ ∀ i, 0 < b.coord i x
  have hx : Finset.univ.affineCombination ℝ T.points (fun i ↦ b.coord i x) = x :=
    b.affineCombination_coord_eq_self x
  have hmem : x ∈ T.interior ↔ ∀ i, b.coord i x ∈ Ioo (0 : ℝ) 1 := by
    conv_lhs => rw [← hx]
    exact T.affineCombination_mem_interior_iff (b.sum_coord_apply_eq_one x)
  rw [hmem]
  simp only [Set.mem_Ioo]
  refine ⟨fun h i ↦ (h i).1, fun h i ↦ ⟨h i, ?_⟩⟩
  have hs := b.sum_coord_apply_eq_one x
  rw [Fin.sum_univ_three] at hs
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have hi : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases hi i with rfl | rfl | rfl <;> linarith

private theorem triangle_closed_ae_eq_interior (T : Triangle ℝ 𝔼) :
    T.closedInterior =ᵐ[volume] T.interior := by
  have hconv : Convex ℝ T.closedInterior := by
    rw [← T.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  rw [triangle_interior_eq_topological]
  exact (interior_ae_eq_of_null_frontier (hconv.addHaar_frontier volume)).symm

private theorem triangleArea_pos (T : Triangle ℝ 𝔼) :
    0 < volume.real T.closedInterior := by
  have hne : (interior T.closedInterior).Nonempty := by
    rw [← T.convexHull_eq_closedInterior, interior_convexHull_nonempty_iff_affineSpan_eq_top]
    exact T.span_eq_top plane_finrank
  exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hne).ne'
    T.isCompact_closedInterior.measure_ne_top

private theorem triangleArea_additive {n : ℕ} (T : Triangle ℝ 𝔼) (Ts : Fin n → Triangle ℝ 𝔼)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Ts i).interior (Ts j).interior))
    (hunion : ⋃ i, (Ts i).closedInterior = T.closedInterior) :
    volume.real T.closedInterior = ∑ i, volume.real (Ts i).closedInterior := by
  have hAE : (⋃ i, (Ts i).closedInterior) =ᵐ[volume] ⋃ i, (Ts i).interior := by
    exact Filter.EventuallyEq.countable_iUnion (fun i ↦ triangle_closed_ae_eq_interior (Ts i))
  have hmeas (i : Fin n) : MeasurableSet (Ts i).interior := by
    rw [triangle_interior_eq_topological]
    exact isOpen_interior.measurableSet
  have hfin (i : Fin n) : volume (Ts i).interior ≠ ∞ :=
    measure_ne_top_of_subset (Ts i).interior_subset_closedInterior
      (Ts i).isCompact_closedInterior.measure_ne_top
  rw [← hunion, measureReal_congr hAE, measureReal_iUnion_fintype hdisj hmeas hfin]
  exact Finset.sum_congr rfl (fun i _ ↦
    (measureReal_congr (triangle_closed_ae_eq_interior (Ts i))).symm)

private theorem triangleVolume_congruent (T S : Triangle ℝ 𝔼)
    (hdist : ∀ j k, dist (T.points j) (T.points k) = dist (S.points j) (S.points k)) :
    volume T.closedInterior = volume S.closedInterior := by
  let v := (triangleAreaBasis S).basisOf 0
  let w := (triangleAreaBasis T).basisOf 0
  let e := v.equiv w (Equiv.refl _)
  have he (i : { j : Fin 3 // j ≠ 0 }) : e (v i) = w i := by
    exact v.equiv_apply i w (Equiv.refl _)
  have hv (i : { j : Fin 3 // j ≠ 0 }) : v i = S.points i -ᵥ S.points 0 :=
    (triangleAreaBasis S).basisOf_apply 0 i
  have hw (i : { j : Fin 3 // j ≠ 0 }) : w i = T.points i -ᵥ T.points 0 :=
    (triangleAreaBasis T).basisOf_apply 0 i
  have hnorm (i : Fin 3) : ‖T.points i -ᵥ T.points 0‖ = ‖S.points i -ᵥ S.points 0‖ := by
    simpa only [dist_eq_norm_vsub 𝔼] using hdist i 0
  have hGram (i j : { k : Fin 3 // k ≠ 0 }) : ⟪w i, w j⟫_ℝ = ⟪v i, v j⟫_ℝ := by
    have hT := norm_sub_sq_real (T.points i -ᵥ T.points 0) (T.points j -ᵥ T.points 0)
    have hS := norm_sub_sq_real (S.points i -ᵥ S.points 0) (S.points j -ᵥ S.points 0)
    rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub 𝔼, hnorm i, hnorm j] at hT
    rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub 𝔼] at hS
    rw [hdist] at hT
    rw [hw, hw, hv, hv]
    linarith only [hT, hS]
  have hInner (x y : 𝔼) : ⟪e x, e y⟫_ℝ = ⟪x, y⟫_ℝ := by
    rw [← v.sum_repr x, ← v.sum_repr y]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, he, hGram]
  have hNorm (x : 𝔼) : ‖e x‖ = ‖x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simpa only [real_inner_self_eq_norm_sq] using hInner x x
  let f := AffineEquiv.ofLinearEquiv e (S.points 0) (T.points 0)
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    simp only [f, AffineEquiv.ofLinearEquiv_apply, dist_vadd_cancel_right]
    rw [dist_eq_norm, ← map_sub, hNorm, ← dist_eq_norm, dist_vsub_cancel_right]
  have hTri : S.map f.toAffineMap f.injective = T := by
    apply Simplex.ext
    intro i
    change f (S.points i) = T.points i
    by_cases hi : i = 0
    · subst i
      simp [f]
    · have h := he ⟨i, hi⟩
      rw [hv, hw] at h
      simp only [f, AffineEquiv.ofLinearEquiv_apply, h, vsub_vadd]
  rw [← hTri, S.closedInterior_map f.injective]
  simpa only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, AffineEquiv.coe_toAffineMap] using
    hf.euclideanHausdorffMeasure_image (d := 2) S.closedInterior

private theorem triangleArea_scale (T S : Triangle ℝ 𝔼) {t : ℝ} (ht : 0 < t)
    (σ : Equiv.Perm (Fin 3))
    (hdist : ∀ j k, dist (T.points j) (T.points k) = t * dist (S.points (σ j)) (S.points (σ k))) :
    volume.real T.closedInterior = t * t * volume.real S.closedInterior := by
  let U := S.reindex σ.symm
  let f : 𝔼 →ᵃ[ℝ] 𝔼 := AffineMap.homothety 0 t
  have hf : Function.Injective f := AffineMap.homothety_injective 0 ht.ne'
  let V := U.map f hf
  have hU (i : Fin 3) : U.points i = S.points (σ i) := by simp [U]
  have hcongr (j k : Fin 3) : dist (T.points j) (T.points k) = dist (V.points j) (V.points k) := by
    change dist (T.points j) (T.points k) = dist (f (U.points j)) (f (U.points k))
    simp only [f, AffineMap.homothety_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
      dist_smul₀, Real.norm_eq_abs, abs_of_pos ht, hU]
    exact hdist j k
  rw [measureReal_def, triangleVolume_congruent T V hcongr, U.closedInterior_map hf]
  change (volume (AffineMap.homothety (0 : 𝔼) t '' U.closedInterior)).toReal = _
  rw [Measure.addHaar_image_homothety, plane_finrank, abs_of_nonneg (sq_nonneg t), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg t), pow_two]
  simp only [U, Simplex.closedInterior_reindex, measureReal_def]

/-- A finite tiling by triangles of common inverse scale `t` has `t²` tiles. -/
theorem sq_scale_eq_card_of_triangle_tiling {n : ℕ} (T : Triangle ℝ 𝔼)
    (Ts : Fin n → Triangle ℝ 𝔼) (hdisj : Pairwise (fun i j ↦ Disjoint (Ts i).interior (Ts j).interior))
    (hunion : ⋃ i, (Ts i).closedInterior = T.closedInterior) {t : ℝ} (ht : 0 < t)
    (hscale : ∀ i, ∃ σ : Equiv.Perm (Fin 3), ∀ j k,
      dist (T.points j) (T.points k) = t * dist ((Ts i).points (σ j)) ((Ts i).points (σ k))) :
    t * t = (n : ℝ) := by
  have harea (i : Fin n) : volume.real T.closedInterior = t * t * volume.real (Ts i).closedInterior := by
    obtain ⟨σ, hσ⟩ := hscale i
    exact triangleArea_scale T (Ts i) ht σ hσ
  apply mul_right_cancel₀ (triangleArea_pos T).ne'
  calc
    t * t * volume.real T.closedInterior = t * t * ∑ i, volume.real (Ts i).closedInterior :=
      congrArg (t * t * ·) (triangleArea_additive T Ts hdisj hunion)
    _ = ∑ i : Fin n, t * t * volume.real (Ts i).closedInterior := Finset.mul_sum _ _ _
    _ = ∑ _ : Fin n, volume.real T.closedInterior := Finset.sum_congr rfl (fun i _ ↦ (harea i).symm)
    _ = (n : ℝ) * volume.real T.closedInterior := by simp

#print axioms triangle_interior_eq_topological
#print axioms sq_scale_eq_card_of_triangle_tiling

end Kako.Geometry.Unit06

/-! The integer matrix implication used in the square-tiling criterion of
`Erdos633.isCuttable_iff_isSquare_of_linearIndependent`. The geometric
boundary and similarity prerequisites are explicit. -/
namespace Kako.Geometry.Unit06

open Matrix

theorem square_of_three_boundary_lengths (M : Matrix (Fin 3) (Fin 3) ℤ)
    (a : Fin 3 → ℝ) (ha : LinearIndependent ℤ a) {n : ℕ} {t : ℝ}
    (harea : t * t = n) (hboundary : ∀ i, ∑ j, (M i j : ℝ) * a j = t * a i) :
    IsSquare n := by
  have hdouble (i : Fin 3) : ∑ j, ((M * M) i j : ℝ) * a j = (n : ℝ) * a i := by
    calc
      _ = ∑ j, ∑ k, ((M i k : ℝ) * (M k j : ℝ)) * a j := by
        simp [Matrix.mul_apply, Finset.sum_mul]
      _ = ∑ k, (M i k : ℝ) * ∑ j, (M k j : ℝ) * a j := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ k, t * ((M i k : ℝ) * a k) := by
        simp_rw [hboundary, mul_left_comm]
      _ = (n : ℝ) * a i := by
        rw [← Finset.mul_sum, hboundary, ← mul_assoc, harea]
  have hM : M * M = Matrix.diagonal fun _ => (n : ℤ) := by
    classical
    ext i j
    let w : Fin 3 → ℤ := fun k => (M * M) i k - if i = k then (n : ℤ) else 0
    have hzero : ∑ k, w k • a k = 0 := by
      simp only [w, sub_smul, Finset.sum_sub_distrib, zsmul_eq_mul, hdouble]
      simp [apply_ite (fun r : ℤ => (r : ℝ)), ite_mul]
    have hw := (linearIndependent_iff'.1 ha) Finset.univ w hzero j (Finset.mem_univ j)
    exact (sub_eq_zero.mp hw).trans (by simp [Matrix.diagonal_apply])
  have hdet : M.det ^ 2 = (n : ℤ) ^ 3 := by
    rw [pow_two, ← Matrix.det_mul, hM, Matrix.det_diagonal]
    simp
  have hnat : M.det.natAbs ^ 2 = n ^ 3 := by
    simpa using congrArg Int.natAbs hdet
  by_cases hn : n = 0
  · exact hn ▸ ⟨0, rfl⟩
  have hnD : n ^ 2 ∣ M.det.natAbs ^ 2 := ⟨n, by rw [hnat, pow_succ]⟩
  obtain ⟨k, hk⟩ := (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hnD
  refine (isSquare_iff_exists_sq n).mpr ⟨k, ?_⟩
  have heq : n ^ 2 * n = n ^ 2 * k ^ 2 := by
    rw [← pow_succ, ← hnat, hk, mul_pow]
  exact mul_left_cancel₀ (pow_ne_zero _ hn) heq

#print axioms square_of_three_boundary_lengths

end Kako.Geometry.Unit06

/-!
The boundary-matrix step for the congruent-triangle tiling criterion of Soifer,
*Is There Anything Beyond the Solution?*, and Beeson,
*Tiling triangle ABC with congruent triangles similar to ABC*, §6–7.
We work with the original closed-interior cover and disjoint-interior conditions.
-/

noncomputable section

namespace Kako.Geometry.Unit06.BoundaryEdges

open Affine AffineMap Filter Set MeasureTheory
open scoped BigOperators ENNReal Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Tri" => Triangle ℝ Plane

private def basis (D : Tri) : AffineBasis (Fin 3) ℝ Plane :=
  ⟨D.points, D.independent, D.span_eq_top finrank_euclideanSpace_fin⟩

private def coord (D : Tri) (j : Fin 3) : Plane →ᵃ[ℝ] ℝ :=
  (basis D).coord j

private theorem coord_vertex (D : Tri) (j k : Fin 3) :
    coord D j (D.points k) = if j = k then 1 else 0 :=
  (basis D).coord_apply j k

private theorem coord_sum (D : Tri) (x : Plane) : ∑ j, coord D j x = 1 :=
  (basis D).sum_coord_apply_eq_one x

private theorem coord_combination (D : Tri) (x : Plane) :
    Finset.univ.affineCombination ℝ D.points (fun j => coord D j x) = x :=
  (basis D).affineCombination_coord_eq_self x

private theorem affine_eq_coord_sum (D : Tri) (f : Plane →ᵃ[ℝ] ℝ) (x : Plane) :
    f x = ∑ j, coord D j x * f (D.points j) := by
  calc
    f x = f (Finset.univ.affineCombination ℝ D.points (fun j => coord D j x)) :=
      congrArg f (coord_combination D x).symm
    _ = Finset.univ.affineCombination ℝ (f ∘ D.points) (fun j => coord D j x) :=
      Finset.univ.map_affineCombination D.points _ (coord_sum D x) f
    _ = _ := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (coord_sum D x)]
      rfl

private theorem coord_lineMap (D : Tri) (j : Fin 3) (x y : Plane) (e : ℝ) :
    coord D j (lineMap x y e) = (1 - e) * coord D j x + e * coord D j y := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]

private theorem coord_mem_Icc {D : Tri} {x : Plane} (h : x ∈ D.closedInterior) :
    ∀ j, coord D j x ∈ Icc (0 : ℝ) 1 := by
  rw [← coord_combination D x, D.affineCombination_mem_closedInterior_iff (coord_sum D x)] at h
  exact h

private theorem coord_nonneg {D : Tri} {x : Plane} (h : x ∈ D.closedInterior) :
    ∀ j, 0 ≤ coord D j x :=
  fun j => (coord_mem_Icc h j).1

private theorem interior_of_coord_pos {D : Tri} {x : Plane}
    (h : ∀ j, 0 < coord D j x) : x ∈ D.interior := by
  rw [← coord_combination D x, D.affineCombination_mem_interior_iff (coord_sum D x)]
  have hsum := coord_sum D x
  rw [Fin.sum_univ_three] at hsum
  intro j
  refine ⟨h j, ?_⟩
  have h₀ : coord D 0 x < 1 := by linarith [h 1, h 2]
  have h₁ : coord D 1 x < 1 := by linarith [h 0, h 2]
  have h₂ : coord D 2 x < 1 := by linarith [h 0, h 1]
  fin_cases j <;> assumption

private theorem coord_face {D : Tri} {f : Plane →ᵃ[ℝ] ℝ} {k : Fin 3}
    (h : ∀ j, j ≠ k → f (D.points j) = 0) (x : Plane) :
    f x = coord D k x * f (D.points k) := by
  rw [affine_eq_coord_sum D f, Finset.sum_eq_single k _ (by simp)]
  intro j _ hj
  rw [h j hj, mul_zero]

private theorem eventually_mem_interior_of_face
    {D : Tri} {f : Plane →ᵃ[ℝ] ℝ} {k : Fin 3} {x y : Plane}
    (hface : ∀ j, j ≠ k → f (D.points j) = 0)
    (hk : 0 < f (D.points k)) (hx : f x = 0) (hy : 0 < f y)
    (hxpos : ∀ j, j ≠ k → 0 < coord D j x) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), lineMap x y e ∈ D.interior := by
  have hxk : coord D k x = 0 := by
    rw [coord_face hface x] at hx
    exact (mul_eq_zero.mp hx).resolve_right hk.ne'
  have hyk : 0 < coord D k y := by
    rw [coord_face hface y] at hy
    exact pos_of_mul_pos_left hy hk.le
  have hpos (j : Fin 3) : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < coord D j (lineMap x y e) := by
    obtain rfl | hj := eq_or_ne j k
    · filter_upwards [self_mem_nhdsWithin] with e he
      rw [coord_lineMap, hxk, mul_zero, zero_add]
      exact mul_pos (show 0 < e from he) hyk
    · have hc : Continuous (fun e : ℝ => (1-e) * coord D j x + e * coord D j y) := by
        fun_prop
      have he : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < (1-e) * coord D j x + e * coord D j y :=
        hc.continuousAt.eventually (lt_mem_nhds (by simpa using hxpos j hj))
      filter_upwards [he.filter_mono nhdsWithin_le_nhds] with e h
      rwa [coord_lineMap]
  filter_upwards [Filter.eventually_all.mpr hpos] with e he
  exact interior_of_coord_pos he

private theorem shared_open_edges_not_disjoint
    {D₁ D₂ : Tri} {f : Plane →ᵃ[ℝ] ℝ} {k₁ k₂ : Fin 3} {x y : Plane}
    (hface₁ : ∀ j, j ≠ k₁ → f (D₁.points j) = 0)
    (hface₂ : ∀ j, j ≠ k₂ → f (D₂.points j) = 0)
    (hk₁ : 0 < f (D₁.points k₁)) (hk₂ : 0 < f (D₂.points k₂))
    (hx : f x = 0) (hy : 0 < f y)
    (hx₁ : ∀ j, j ≠ k₁ → 0 < coord D₁ j x)
    (hx₂ : ∀ j, j ≠ k₂ → 0 < coord D₂ j x) :
    ¬ Disjoint D₁.interior D₂.interior := by
  intro hdisjoint
  obtain ⟨e, he₁, he₂⟩ := ((eventually_mem_interior_of_face hface₁ hk₁ hx hy hx₁).and
    (eventually_mem_interior_of_face hface₂ hk₂ hx hy hx₂)).exists
  exact Set.disjoint_left.mp hdisjoint he₁ he₂

#print axioms shared_open_edges_not_disjoint

private theorem cyclic_distinct (j : Fin 3) :
    j ≠ j + 1 ∧ j ≠ j + 2 ∧ j + 1 ≠ j + 2 := by
  fin_cases j <;> decide

private theorem cyclic_cases (i j : Fin 3) :
    j = i ∨ j = i + 1 ∨ j = i + 2 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem cyclic_sum (w : Fin 3 → ℝ) (j : Fin 3) :
    (∑ k, w k) = w j + w (j + 1) + w (j + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases j
  · rfl
  · change _ = w 1 + w 2 + w 0
    abel
  · change _ = w 2 + w 0 + w 1
    abel

private def edgeLine (D : Tri) (j : Fin 3) : ℝ →ᵃ[ℝ] Plane :=
  lineMap (D.points j) (D.points (j + 1))

private theorem coord_edge_first (D : Tri) (j : Fin 3) (u : ℝ) :
    coord D j (edgeLine D j u) = 1 - u := by
  simp [edgeLine, AffineMap.lineMap_apply_ring, coord_vertex, (cyclic_distinct j).1]

private theorem coord_edge_second (D : Tri) (j : Fin 3) (u : ℝ) :
    coord D (j + 1) (edgeLine D j u) = u := by
  simp [edgeLine, AffineMap.lineMap_apply_ring, coord_vertex, (cyclic_distinct j).1.symm]

private theorem coord_edge_opposite (D : Tri) (j : Fin 3) (u : ℝ) :
    coord D (j + 2) (edgeLine D j u) = 0 := by
  simp [edgeLine, coord_vertex,
    (cyclic_distinct j).2.1.symm, (cyclic_distinct j).2.2.symm]

private theorem eq_edgeLine (D : Tri) (j : Fin 3) {x : Plane}
    (hx : coord D (j + 2) x = 0) : x = edgeLine D j (coord D (j + 1) x) := by
  apply (basis D).ext_elem
  intro k
  change coord D k x = coord D k (edgeLine D j (coord D (j + 1) x))
  rcases cyclic_cases j k with hk | hk | hk
  · rw [hk, coord_edge_first]
    have h := coord_sum D x
    rw [cyclic_sum _ j, hx, add_zero] at h
    linarith
  · rw [hk, coord_edge_second]
  · rw [hk, coord_edge_opposite, hx]

private theorem edgeLine_mem_closedInterior (D : Tri) (j : Fin 3) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : edgeLine D j u ∈ D.closedInterior := by
  have hconv : Convex ℝ D.closedInterior :=
    D.convexHull_eq_closedInterior ▸ convex_convexHull ℝ (Set.range D.points)
  exact hconv.lineMap_mem (D.point_mem_closedInterior j) (D.point_mem_closedInterior (j + 1)) hu

private def onSide (T D : Tri) (i j : Fin 3) : Prop :=
  coord T (i + 2) (D.points j) = 0 ∧ coord T (i + 2) (D.points (j + 1)) = 0

private theorem onSide_vanish {T D : Tri} {i j : Fin 3} (h : onSide T D i j) :
    ∀ k, k ≠ j + 2 → coord T (i + 2) (D.points k) = 0 := by
  intro k hk
  rcases cyclic_cases j k with rfl | rfl | rfl
  · exact h.1
  · exact h.2
  · exact (hk rfl).elim

private theorem onSide_opposite_pos {T D : Tri} {i j : Fin 3} (h : onSide T D i j)
    (hsub : D.closedInterior ⊆ T.closedInterior) :
    0 < coord T (i + 2) (D.points (j + 2)) := by
  refine lt_of_le_of_ne (coord_nonneg (hsub (D.point_mem_closedInterior _)) _) ?_
  intro he
  have hval := coord_face (onSide_vanish h) (T.points (i + 2))
  rw [coord_vertex, if_pos rfl, ← he, mul_zero] at hval
  exact one_ne_zero hval

private theorem onSide_unique {T D : Tri} {i j k : Fin 3} (hj : onSide T D i j)
    (hk : onSide T D i k) (hsub : D.closedInterior ⊆ T.closedInterior) : j = k := by
  by_contra hne
  have hop : j + 2 ≠ k + 2 := fun h => hne (add_right_cancel h)
  exact (onSide_opposite_pos hj hsub).ne' (onSide_vanish hk _ hop)

private def projectedLower (T D : Tri) (i j : Fin 3) : ℝ :=
  min (coord T (i + 1) (D.points j)) (coord T (i + 1) (D.points (j + 1)))

private def projectedUpper (T D : Tri) (i j : Fin 3) : ℝ :=
  max (coord T (i + 1) (D.points j)) (coord T (i + 1) (D.points (j + 1)))

private theorem lift_projected_open_edge {T D : Tri} {i j : Fin 3} {s : ℝ}
    (hon : onSide T D i j)
    (hs : s ∈ Ioo (projectedLower T D i j) (projectedUpper T D i j)) :
    ∀ k, k ≠ j + 2 → 0 < coord D k (edgeLine T i s) := by
  let a := coord T (i + 1) (D.points j)
  let b := coord T (i + 1) (D.points (j + 1))
  change s ∈ Ioo (min a b) (max a b) at hs
  have hab : a ≠ b := by
    intro he
    simp [he] at hs
  rw [← openSegment_eq_Ioo' hab, openSegment_eq_image_lineMap] at hs
  obtain ⟨u, hu, rhs⟩ := hs
  have hx : edgeLine D j u = edgeLine T i s := by
    have hz : coord T (i + 2) (edgeLine D j u) = 0 := by
      simp [edgeLine, hon.1, hon.2]
    rw [eq_edgeLine T i hz]
    change edgeLine T i (coord T (i + 1) (lineMap (D.points j) (D.points (j + 1)) u)) = _
    rw [AffineMap.apply_lineMap, rhs]
  intro k hne
  rw [← hx]
  rcases cyclic_cases j k with hk | hk | hk
  · rw [hk, coord_edge_first]
    exact sub_pos.mpr hu.2
  · rw [hk, coord_edge_second]
    exact hu.1
  · exact (hne hk).elim

private theorem disjoint_projected_open_edges {T D₁ D₂ : Tri} {i j k : Fin 3}
    (h₁ : onSide T D₁ i j) (h₂ : onSide T D₂ i k)
    (hsub₁ : D₁.closedInterior ⊆ T.closedInterior)
    (hsub₂ : D₂.closedInterior ⊆ T.closedInterior)
    (hdisj : Disjoint D₁.interior D₂.interior) :
    Disjoint (Ioo (projectedLower T D₁ i j) (projectedUpper T D₁ i j))
      (Ioo (projectedLower T D₂ i k) (projectedUpper T D₂ i k)) := by
  rw [Set.disjoint_left]
  intro s hs₁ hs₂
  have hy : 0 < coord T (i + 2) (T.points (i + 2)) := by simp [coord_vertex]
  exact shared_open_edges_not_disjoint (onSide_vanish h₁) (onSide_vanish h₂)
    (onSide_opposite_pos h₁ hsub₁) (onSide_opposite_pos h₂ hsub₂)
    (coord_edge_opposite T i s) hy (lift_projected_open_edge h₁ hs₁)
    (lift_projected_open_edge h₂ hs₂) hdisj

#print axioms disjoint_projected_open_edges

private def edgesOnSide {n : ℕ} (T : Tri) (Ts : Fin n → Tri) (i : Fin 3) :
    Finset (Fin n × Fin 3) := by
  classical
  exact Finset.univ.filter fun p => onSide T (Ts p.1) i p.2

private theorem mem_edgesOnSide {n : ℕ} {T : Tri} {Ts : Fin n → Tri} {i : Fin 3}
    {p : Fin n × Fin 3} :
    p ∈ edgesOnSide T Ts i ↔ onSide T (Ts p.1) i p.2 := by
  classical
  simp [edgesOnSide]

private def projectedVertices {n : ℕ} (T : Tri) (Ts : Fin n → Tri) (i : Fin 3) : Set ℝ :=
  Set.range fun p : Fin n × Fin 3 => coord T (i + 1) ((Ts p.1).points p.2)

private theorem tiles_sub {n : ℕ} {T : Tri} {Ts : Fin n → Tri}
    (hcover : ⋃ k, (Ts k).closedInterior = T.closedInterior) (k : Fin n) :
    (Ts k).closedInterior ⊆ T.closedInterior :=
  hcover ▸ Set.subset_iUnion (fun k => (Ts k).closedInterior) k

private theorem side_has_edge_or_vertex {n : ℕ} {T : Tri} {Ts : Fin n → Tri}
    (hcover : ⋃ k, (Ts k).closedInterior = T.closedInterior) (i : Fin 3) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    u ∈ (⋃ p ∈ edgesOnSide T Ts i,
      Icc (projectedLower T (Ts p.1) i p.2) (projectedUpper T (Ts p.1) i p.2))
      ∪ projectedVertices T Ts i := by
  let x := edgeLine T i u
  let f := coord T (i + 2)
  let q := coord T (i + 1)
  have hxT : x ∈ T.closedInterior := edgeLine_mem_closedInterior T i hu
  have hfx : f x = 0 := coord_edge_opposite T i u
  have hqx : q x = u := coord_edge_second T i u
  obtain ⟨a, hxD⟩ := Set.mem_iUnion.mp (hcover.symm ▸ hxT)
  let D := Ts a
  have hD := tiles_sub hcover a
  have hf_nonneg (k : Fin 3) : 0 ≤ f (D.points k) :=
    coord_nonneg (hD (D.point_mem_closedInterior k)) (i + 2)
  obtain ⟨k, hk⟩ : ∃ k, 0 < f (D.points k) := by
    by_contra! h
    have hz (k) : f (D.points k) = 0 := le_antisymm (h k) (hf_nonneg k)
    have hsum := affine_eq_coord_sum D f (T.points (i + 2))
    simp [hz, f, coord_vertex] at hsum
  have hweight_zero (j : Fin 3) (hj : f (D.points j) ≠ 0) : coord D j x = 0 := by
    have hsum : ∑ k, coord D k x * f (D.points k) = 0 :=
      (affine_eq_coord_sum D f x).symm.trans hfx
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (coord_nonneg hxD k) (hf_nonneg k))).mp hsum j (Finset.mem_univ _)
    exact (mul_eq_zero.mp hterm).resolve_right hj
  let j := k + 1
  have hjo : j + 2 = k := by
    dsimp [j]
    fin_cases k <;> decide
  have hjo_zero : coord D (j + 2) x = 0 := hjo ▸ hweight_zero k hk.ne'
  have hx := eq_edgeLine D j hjo_zero
  by_cases hedge : onSide T D i j
  · left
    refine Set.mem_iUnion.mpr ⟨(a, j), Set.mem_iUnion.mpr ⟨mem_edgesOnSide.mpr hedge, ?_⟩⟩
    have hproj : q x = lineMap (q (D.points j)) (q (D.points (j + 1)))
        (coord D (j + 1) x) :=
      (congrArg q hx).trans (AffineMap.apply_lineMap _ _ _ _)
    change u ∈ Icc (min (q (D.points j)) (q (D.points (j + 1))))
        (max (q (D.points j)) (q (D.points (j + 1))))
    rw [← segment_eq_Icc', ← hqx, hproj]
    exact lineMap_mem_segment ℝ _ _ (coord_mem_Icc hxD _)
  · right
    have hne : f (D.points j) ≠ 0 ∨ f (D.points (j + 1)) ≠ 0 := not_and_or.mp hedge
    rcases hne with hn | hn
    · have hw₁ : coord D (j + 1) x = 1 := by
        have hsum := coord_sum D x
        rw [cyclic_sum _ j, hweight_zero j hn, hjo_zero, zero_add, add_zero] at hsum
        exact hsum
      have hxv : x = D.points (j + 1) := by rw [hx, hw₁, edgeLine, lineMap_apply_one]
      exact ⟨(a, j + 1), (congrArg q hxv.symm).trans hqx⟩
    · have hxv : x = D.points j := by
        rw [hx, hweight_zero (j + 1) hn, edgeLine, lineMap_apply_zero]
      exact ⟨(a, j), (congrArg q hxv.symm).trans hqx⟩

#print axioms side_has_edge_or_vertex

private theorem interval_partition_length {ι : Type*} (s : Finset ι) (lo hi : ι → ℝ)
    (hordered : ∀ p ∈ s, lo p ≤ hi p)
    (hsub : ∀ p ∈ s, Icc (lo p) (hi p) ⊆ Icc (0 : ℝ) 1)
    (hdisj : Set.PairwiseDisjoint (↑s : Set ι) (fun p => Ioo (lo p) (hi p)))
    {E : Set ℝ} (hE : E.Finite)
    (hcover : Icc (0 : ℝ) 1 ⊆ (⋃ p ∈ s, Icc (lo p) (hi p)) ∪ E) :
    ∑ p ∈ s, (hi p - lo p) = 1 := by
  have hμ : (∑ p ∈ s, volume (Icc (lo p) (hi p))) = volume (Icc (0 : ℝ) 1) := by
    apply le_antisymm
    · calc
        (∑ p ∈ s, volume (Icc (lo p) (hi p))) = ∑ p ∈ s, volume (Ioo (lo p) (hi p)) :=
          Finset.sum_congr rfl fun _ _ => by rw [Real.volume_Icc, Real.volume_Ioo]
        _ = volume (⋃ p ∈ s, Ioo (lo p) (hi p)) :=
          (measure_biUnion_finset hdisj fun _ _ => measurableSet_Ioo).symm
        _ ≤ volume (Icc (0 : ℝ) 1) := measure_mono (by
          simp only [iUnion_subset_iff]
          exact fun p hp => Ioo_subset_Icc_self.trans (hsub p hp))
    · calc
        volume (Icc (0 : ℝ) 1) ≤ volume ((⋃ p ∈ s, Icc (lo p) (hi p)) ∪ E) :=
          measure_mono hcover
        _ ≤ volume (⋃ p ∈ s, Icc (lo p) (hi p)) + volume E := measure_union_le _ _
        _ ≤ ∑ p ∈ s, volume (Icc (lo p) (hi p)) := by
          rw [hE.measure_zero volume, add_zero]
          exact measure_biUnion_finset_le _ _
  calc
    (∑ p ∈ s, (hi p - lo p)) = ∑ p ∈ s, (volume (Icc (lo p) (hi p))).toReal := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hordered p hp))]
    _ = (∑ p ∈ s, volume (Icc (lo p) (hi p))).toReal :=
      (ENNReal.toReal_sum fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top).symm
    _ = 1 := by rw [hμ, Real.volume_Icc]; norm_num

private theorem edgeLength_eq_projected {T D : Tri} {i j : Fin 3} (h : onSide T D i j) :
    dist (D.points j) (D.points (j + 1)) =
      (projectedUpper T D i j - projectedLower T D i j) * dist (T.points i) (T.points (i + 1)) := by
  have ha := eq_edgeLine T i h.1
  have hb := eq_edgeLine T i h.2
  let a := coord T (i + 1) (D.points j)
  let b := coord T (i + 1) (D.points (j + 1))
  calc
    dist (D.points j) (D.points (j + 1)) = dist (edgeLine T i a) (edgeLine T i b) :=
      congrArg₂ dist ha hb
    _ = _ := by
      change dist (lineMap (T.points i) (T.points (i+1)) a)
          (lineMap (T.points i) (T.points (i+1)) b) = (max a b - min a b) * _
      rw [dist_lineMap_lineMap, Real.dist_eq]
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab, min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
      · rw [max_eq_left hba, min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]

set_option maxHeartbeats 800000 in
private theorem sum_boundary_edge_lengths {n : ℕ} (T : Tri) (Ts : Fin n → Tri)
    (hdisj : Pairwise fun k l => Disjoint (Ts k).interior (Ts l).interior)
    (hcover : ⋃ k, (Ts k).closedInterior = T.closedInterior) (i : Fin 3) :
    (∑ p ∈ edgesOnSide T Ts i, dist ((Ts p.1).points p.2) ((Ts p.1).points (p.2+1))) =
      dist (T.points i) (T.points (i+1)) := by
  let s := edgesOnSide T Ts i
  let lo : Fin n × Fin 3 → ℝ := fun p => projectedLower T (Ts p.1) i p.2
  let hi : Fin n × Fin 3 → ℝ := fun p => projectedUpper T (Ts p.1) i p.2
  have hlower : ∀ p ∈ s, lo p ≤ hi p :=
    fun _ _ => (min_le_left _ _).trans (le_max_left _ _)
  have hsub : ∀ p ∈ s, Icc (lo p) (hi p) ⊆ Icc (0 : ℝ) 1 := by
    intro p _ x hx
    have ha := coord_mem_Icc (tiles_sub hcover p.1 ((Ts p.1).point_mem_closedInterior p.2)) (i+1)
    have hb := coord_mem_Icc (tiles_sub hcover p.1 ((Ts p.1).point_mem_closedInterior (p.2+1))) (i+1)
    exact ⟨(le_min ha.1 hb.1).trans hx.1, hx.2.trans (max_le ha.2 hb.2)⟩
  have hpairwise : Set.PairwiseDisjoint (↑s : Set (Fin n × Fin 3))
      (fun p => Ioo (lo p) (hi p)) := by
    rintro ⟨k, j⟩ hp ⟨l, m⟩ hq hne
    have hp' : onSide T (Ts k) i j :=
      (mem_edgesOnSide (T := T) (Ts := Ts) (i := i) (p := (k, j))).mp hp
    have hq' : onSide T (Ts l) i m :=
      (mem_edgesOnSide (T := T) (Ts := Ts) (i := i) (p := (l, m))).mp hq
    have hkl : k ≠ l := by
      intro he
      subst l
      exact hne (Prod.ext rfl (onSide_unique hp' hq' (tiles_sub hcover k)))
    exact disjoint_projected_open_edges hp' hq' (tiles_sub hcover k)
      (tiles_sub hcover l) (hdisj hkl)
  have hfinite : (projectedVertices T Ts i).Finite := Set.finite_range _
  have hsum := interval_partition_length s lo hi hlower hsub hpairwise hfinite
    (fun _ hu => side_has_edge_or_vertex hcover i hu)
  calc
    _ = ∑ p ∈ s, (hi p - lo p) * dist (T.points i) (T.points (i+1)) :=
        Finset.sum_congr rfl fun p hp =>
          edgeLength_eq_projected ((mem_edgesOnSide (p := p)).mp hp)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

#print axioms sum_boundary_edge_lengths

/-- The entry at `i, j` counts edges of type `j` along side `i` of the large triangle.
The vertex indices in each tile have already been put into correspondence with `T`. -/
theorem exists_boundary_matrix {n : ℕ} (T : Tri) (Ts : Fin n → Tri) (t : ℝ)
    (hdisj : Pairwise fun k l => Disjoint (Ts k).interior (Ts l).interior)
    (hcover : ⋃ k, (Ts k).closedInterior = T.closedInterior)
    (hscale : ∀ k j, dist (T.points j) (T.points (j+1)) =
      t * dist ((Ts k).points j) ((Ts k).points (j+1))) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℤ, ∀ i,
      ∑ j, (M i j : ℝ) * dist (T.points j) (T.points (j+1)) =
        t * dist (T.points i) (T.points (i+1)) := by
  classical
  let fiber (i j : Fin 3) : Finset (Fin n) :=
    Finset.univ.filter fun k => onSide T (Ts k) i j
  refine ⟨fun i j => ((fiber i j).card : ℤ), fun i => ?_⟩
  have hfiber (j : Fin 3) :
      (((fiber i j).card : ℤ) : ℝ) * dist (T.points j) (T.points (j+1)) =
      ∑ k ∈ fiber i j, t * dist ((Ts k).points j) ((Ts k).points (j+1)) := by
    simp only [← hscale, Finset.sum_const, nsmul_eq_mul, Int.cast_natCast]
  calc
    _ = ∑ j, ∑ k ∈ fiber i j, t * dist ((Ts k).points j) ((Ts k).points (j+1)) :=
      Finset.sum_congr rfl fun j _ => hfiber j
    _ = ∑ p ∈ edgesOnSide T Ts i, t * dist ((Ts p.1).points p.2) ((Ts p.1).points (p.2+1)) := by
      simp only [fiber, edgesOnSide, Finset.sum_filter]
      exact (Fintype.sum_prod_type_right
        (fun p : Fin n × Fin 3 => if onSide T (Ts p.1) i p.2 then
          t * dist ((Ts p.1).points p.2) ((Ts p.1).points (p.2+1)) else 0)).symm
    _ = _ := by
      rw [← Finset.mul_sum, sum_boundary_edge_lengths T Ts hdisj hcover]

#print axioms exists_boundary_matrix

end Kako.Geometry.Unit06.BoundaryEdges

namespace Kako.Geometry.Unit06

/-!
# Erdős Problem 633, the square case

Problem: Erdős Problem 633 — sq.
Upstream: formal-conjectures FormalConjectures/ErdosProblems/633.lean:56.
Credit: @ArcaneSgtPepper. Reused from accepted Git blob `183aa69f8cb84ec98039ea8c61b711ac957b8248`.

Idea: write every point of the plane as A + x (B - A) + y (C - A) for the triangle ABC.
The triangle is x, y ≥ 0, x + y ≤ 1. For 0 ≤ a, b < n the piece with index (a, b) is the image
of the triangle under the map p ↦ r p + c, which in coordinates is (x, y) ↦ (r x + α, r y + β):
  * a + b < n : r = 1/n,  α = a/n,       β = b/n        (an upright copy),
  * a + b ≥ n : r = -1/n, α = (n - a)/n, β = (n - b)/n  (a copy turned by a half turn).
All pieces are congruent (distances scale by 1/n), they cover the triangle, and two different
pieces never share an interior point.
-/

open Affine
open scoped Congruent EuclideanGeometry

namespace Erdos633Sq

-- Real arithmetic: the three numbers attached to an index (a, b).

/-- The scaling ratio of the piece with index `(a, b)`. -/
noncomputable def rr (n a b : ℕ) : ℝ := if a + b < n then 1 / (n : ℝ) else -(1 / (n : ℝ))

/-- The first coordinate offset of the piece with index `(a, b)`. -/
noncomputable def aa (n a b : ℕ) : ℝ := if a + b < n then (a : ℝ) / n else ((n : ℝ) - a) / n

/-- The second coordinate offset of the piece with index `(a, b)`. -/
noncomputable def bb (n a b : ℕ) : ℝ := if a + b < n then (b : ℝ) / n else ((n : ℝ) - b) / n

lemma rr_ne_zero {n : ℕ} (hn : n ≠ 0) (a b : ℕ) : rr n a b ≠ 0 := by
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold rr
  split_ifs <;> simp [hN]

lemma abs_rr (n a b : ℕ) : |rr n a b| = 1 / (n : ℝ) := by
  have h : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  unfold rr
  split_ifs
  · exact abs_of_nonneg h
  · rw [abs_neg]; exact abs_of_nonneg h

/-- Each piece stays inside the big triangle. -/
lemma inside {n : ℕ} (hn : n ≠ 0) {a b : ℕ} (ha : a < n) (hb : b < n) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) :
    0 ≤ rr n a b * s + aa n a b ∧ 0 ≤ rr n a b * t + bb n a b ∧
      (rr n a b * s + aa n a b) + (rr n a b * t + bb n a b) ≤ 1 := by
  have hN : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have ha' : (a : ℝ) + 1 ≤ n := by exact_mod_cast ha
  have hb' : (b : ℝ) + 1 ≤ n := by exact_mod_cast hb
  unfold rr aa bb
  split_ifs with h
  · have h' : (a : ℝ) + b + 1 ≤ n := by exact_mod_cast h
    simp only [div_mul_eq_mul_div, one_mul, ← add_div, div_le_one hN]
    exact ⟨by positivity, by positivity, by linarith⟩
  · have h' : (n : ℝ) ≤ a + b := by exact_mod_cast not_lt.1 h
    simp only [neg_mul, div_mul_eq_mul_div, one_mul, ← neg_div, ← add_div,
      div_le_one hN]
    exact ⟨div_nonneg (by linarith) hN.le, div_nonneg (by linarith) hN.le, by linarith⟩

/-- The pieces cover the big triangle. -/
lemma cover {n : ℕ} (hn : n ≠ 0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    ∃ a b : ℕ, a < n ∧ b < n ∧ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧
      x = rr n a b * s + aa n a b ∧ y = rr n a b * t + bb n a b := by
  have hN : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hN' : (n : ℝ) ≠ 0 := hN.ne'
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = n * x := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = n * y := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hXY : X + Y ≤ n := by
    rw [hX, hY]
    nlinarith
  have hx' : x = X / n := by rw [hX]; field_simp
  have hy' : y = Y / n := by rw [hY]; field_simp
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ⌊X⌋₊ := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌊Y⌋₊ := ⟨_, rfl⟩
  have hi1 : (i : ℝ) ≤ X := by rw [hi]; exact Nat.floor_le hX0
  have hi2 : X < i + 1 := by rw [hi]; exact Nat.lt_floor_add_one X
  have hj1 : (j : ℝ) ≤ Y := by rw [hj]; exact Nat.floor_le hY0
  have hj2 : Y < j + 1 := by rw [hj]; exact Nat.lt_floor_add_one Y
  by_cases h1 : (X - i) + (Y - j) ≤ 1
  · by_cases h2 : i + j < n
    · -- an upright piece
      refine ⟨i, j, by omega, by omega, X - i, Y - j, by linarith, by linarith, h1, ?_, ?_⟩
      · rw [hx']; simp only [rr, aa, if_pos h2]; ring
      · rw [hy']; simp only [rr, bb, if_pos h2]; ring
    · -- the point is a lattice point on the long side
      have h3 : (n : ℝ) ≤ i + j := by exact_mod_cast not_lt.1 h2
      have hXi : X = i := by linarith
      have hYj : Y = j := by linarith
      have hij : i + j = n := by
        have h4 : ((i + j : ℕ) : ℝ) ≤ n := by push_cast; linarith
        have h5 : i + j ≤ n := by exact_mod_cast h4
        omega
      rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · have h6 : 0 + (n - 1) < n := by omega
        have h7 : ((n - 1 : ℕ) : ℝ) + 1 = n := by
          have : n - 1 + 1 = n := by omega
          exact_mod_cast this
        have hjn : (j : ℝ) = n := by
          have : j = n := by omega
          exact_mod_cast this
        refine ⟨0, n - 1, by omega, by omega, 0, 1, le_rfl, zero_le_one, by norm_num, ?_, ?_⟩
        · rw [hx', hXi, hi0]; simp only [rr, aa, if_pos h6]; simp
        · rw [hy', hYj, hjn]; simp only [rr, bb, if_pos h6]
          rw [show 1 / (n : ℝ) * 1 + ((n - 1 : ℕ) : ℝ) / n = (((n - 1 : ℕ) : ℝ) + 1) / n by ring, h7]
      · have h6 : (i - 1) + j < n := by omega
        have h7 : ((i - 1 : ℕ) : ℝ) + 1 = i := by
          have : i - 1 + 1 = i := by omega
          exact_mod_cast this
        refine ⟨i - 1, j, by omega, by omega, 1, 0, zero_le_one, le_rfl, by norm_num, ?_, ?_⟩
        · rw [hx', hXi]; simp only [rr, aa, if_pos h6]
          rw [show 1 / (n : ℝ) * 1 + ((i - 1 : ℕ) : ℝ) / n = (((i - 1 : ℕ) : ℝ) + 1) / n by ring, h7]
        · rw [hy', hYj]; simp only [rr, bb, if_pos h6]; ring
  · -- a piece turned by a half turn
    have h1' : 1 < (X - i) + (Y - j) := not_le.1 h1
    have h2 : i + j + 2 ≤ n := by
      have h3 : ((i + j + 1 : ℕ) : ℝ) < n := by push_cast; linarith
      have h4 : i + j + 1 < n := by exact_mod_cast h3
      omega
    have h5 : ¬ ((n - 1 - i) + (n - 1 - j) < n) := by omega
    have h6 : ((n - 1 - i : ℕ) : ℝ) + i + 1 = n := by
      have : n - 1 - i + i + 1 = n := by omega
      exact_mod_cast this
    have h7 : ((n - 1 - j : ℕ) : ℝ) + j + 1 = n := by
      have : n - 1 - j + j + 1 = n := by omega
      exact_mod_cast this
    refine ⟨n - 1 - i, n - 1 - j, by omega, by omega, i + 1 - X, j + 1 - Y,
      by linarith, by linarith, by linarith, ?_, ?_⟩
    · rw [hx']; simp only [rr, aa, if_neg h5]
      rw [show (n : ℝ) - ((n - 1 - i : ℕ) : ℝ) = i + 1 by linarith]
      ring
    · rw [hy']; simp only [rr, bb, if_neg h5]
      rw [show (n : ℝ) - ((n - 1 - j : ℕ) : ℝ) = j + 1 by linarith]
      ring

/-- Two pieces sharing an interior point have the same index. -/
lemma disj {n : ℕ} (hn : n ≠ 0) {a b a' b' : ℕ} {s t s' t' : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1) (hs' : 0 < s') (ht' : 0 < t') (hst' : s' + t' < 1)
    (h1 : rr n a b * s + aa n a b = rr n a' b' * s' + aa n a' b')
    (h2 : rr n a b * t + bb n a b = rr n a' b' * t' + bb n a' b') : a = a' ∧ b = b' := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have same {i j : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : x < 1) (hy' : y < 1)
      (e : x + i = y + j) : i = j := by
    have h : (i : ℝ) < j + 1 := by linarith
    have h' : (j : ℝ) < i + 1 := by linarith
    have hi : i < j + 1 := by exact_mod_cast h
    have hj : j < i + 1 := by exact_mod_cast h'
    omega
  have cross {i j : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : x < 1) (hy' : y < 1)
      (e : x + i = -y + ((n : ℝ) - j)) : (i : ℝ) + j + 1 = n := by
    have h : (i : ℝ) + j < n := by linarith
    have h' : (n : ℝ) < i + j + 2 := by linarith
    have hi : i + j < n := by exact_mod_cast h
    have hj : n < i + j + 2 := by exact_mod_cast h'
    exact_mod_cast (show i + j + 1 = n by omega)
  unfold rr aa at h1
  unfold rr bb at h2
  split_ifs at h1 h2 <;> field_simp [hn'] at h1 h2
  · exact ⟨same hs hs' (by linarith) (by linarith) (by linarith),
      same ht ht' (by linarith) (by linarith) (by linarith)⟩
  · have h := cross (i := a) (j := a') hs hs' (by linarith) (by linarith) (by linarith)
    have h' := cross (i := b) (j := b') ht ht' (by linarith) (by linarith) (by linarith)
    exfalso
    linarith
  · have h := cross (i := a') (j := a) hs' hs (by linarith) (by linarith) (by linarith)
    have h' := cross (i := b') (j := b) ht' ht (by linarith) (by linarith) (by linarith)
    exfalso
    linarith
  · exact ⟨same hs hs' (by linarith) (by linarith) (by linarith),
      same ht ht' (by linarith) (by linarith) (by linarith)⟩

-- Geometry: coordinates relative to a triangle.

/-- The affine map `p ↦ r • p + c`. -/
noncomputable def scaleMap (r : ℝ) (c : ℝ²) : ℝ² →ᵃ[ℝ] ℝ² where
  toFun p := r • p + c
  linear := r • LinearMap.id
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_add]
    abel

lemma scaleMap_apply (r : ℝ) (c p : ℝ²) : scaleMap r c p = r • p + c := rfl

lemma scaleMap_injective {r : ℝ} (hr : r ≠ 0) (c : ℝ²) : Function.Injective (scaleMap r c) := by
  intro p q h
  simp only [scaleMap_apply, add_left_inj] at h
  exact smul_right_injective _ hr h

lemma dist_scaleMap (r : ℝ) (c p q : ℝ²) :
    dist (scaleMap r c p) (scaleMap r c q) = |r| * dist p q := by
  simp only [scaleMap_apply, dist_add_right, dist_smul₀, Real.norm_eq_abs]

/-- The point with coordinates `(x, y)` relative to the triangle `T`. -/
noncomputable def bary (T : Triangle ℝ ℝ²) (x y : ℝ) : ℝ² :=
  (1 - x - y) • T.points 0 + x • T.points 1 + y • T.points 2

lemma sum_weights (x y : ℝ) : ∑ i, ![1 - x - y, x, y] i = 1 := by
  have h : ∑ i, ![1 - x - y, x, y] i = 1 - x - y + x + y := by simp [Fin.sum_univ_three]
  rw [h]
  ring

lemma bary_eq_comb (T : Triangle ℝ ℝ²) (x y : ℝ) :
    bary T x y = Finset.univ.affineCombination ℝ T.points ![1 - x - y, x, y] := by
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (sum_weights x y)]
  simp [bary, Fin.sum_univ_three]

lemma comb_eq_bary (T : Triangle ℝ ℝ²) (w : Fin 3 → ℝ) (hw : ∑ i, w i = 1) :
    Finset.univ.affineCombination ℝ T.points w = bary T (w 1) (w 2) := by
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
  have h0 : w 0 = 1 - w 1 - w 2 := by
    rw [Fin.sum_univ_three] at hw
    linarith
  simp [bary, Fin.sum_univ_three, h0]

lemma bary_inj (T : Triangle ℝ ℝ²) {x y x' y' : ℝ} (h : bary T x y = bary T x' y') :
    x = x' ∧ y = y' := by
  rw [bary_eq_comb, bary_eq_comb] at h
  have key := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ T.points).1
    T.independent _ _ (sum_weights x y) (sum_weights x' y') h
  exact ⟨by simpa using congrFun key 1, by simpa using congrFun key 2⟩

lemma mem_closedInterior_iff (T : Triangle ℝ ℝ²) (p : ℝ²) :
    p ∈ T.closedInterior ↔ ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ p = bary T x y := by
  constructor
  · rintro ⟨w, hw, hI, rfl⟩
    have h0 : w 0 = 1 - w 1 - w 2 := by
      rw [Fin.sum_univ_three] at hw
      linarith
    have := (hI 0).1
    exact ⟨w 1, w 2, (hI 1).1, (hI 2).1, by linarith, comb_eq_bary T w hw⟩
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    refine ⟨![1 - x - y, x, y], sum_weights x y, ?_, (bary_eq_comb T x y).symm⟩
    intro i
    fin_cases i
    · exact ⟨by simp; linarith, by simp; linarith⟩
    · exact ⟨by simpa using hx, by simp; linarith⟩
    · exact ⟨by simpa using hy, by simp; linarith⟩

lemma mem_interior_iff (T : Triangle ℝ ℝ²) (p : ℝ²) :
    p ∈ T.interior ↔ ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x + y < 1 ∧ p = bary T x y := by
  constructor
  · rintro ⟨w, hw, hI, rfl⟩
    have h0 : w 0 = 1 - w 1 - w 2 := by
      rw [Fin.sum_univ_three] at hw
      linarith
    have := (hI 0).1
    exact ⟨w 1, w 2, (hI 1).1, (hI 2).1, by linarith, comb_eq_bary T w hw⟩
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    refine ⟨![1 - x - y, x, y], sum_weights x y, ?_, (bary_eq_comb T x y).symm⟩
    intro i
    fin_cases i
    · exact ⟨by simp; linarith, by simp; linarith⟩
    · exact ⟨by simpa using hx, by simp; linarith⟩
    · exact ⟨by simpa using hy, by simp; linarith⟩

-- The pieces.

/-- The translation part of the map producing a piece. -/
noncomputable def cc (T : Triangle ℝ ℝ²) (r α β : ℝ) : ℝ² :=
  (1 - r) • T.points 0 + α • (T.points 1 - T.points 0) + β • (T.points 2 - T.points 0)

lemma scaleMap_bary (T : Triangle ℝ ℝ²) (r α β x y : ℝ) :
    scaleMap r (cc T r α β) (bary T x y) = bary T (r * x + α) (r * y + β) := by
  simp only [scaleMap_apply, cc, bary]
  module

/-- The piece: the image of `T` under `p ↦ r • p + cc T r α β`. -/
noncomputable def tri (T : Triangle ℝ ℝ²) (r α β : ℝ) (hr : r ≠ 0) : Triangle ℝ ℝ² :=
  T.map (scaleMap r (cc T r α β)) (scaleMap_injective hr _)

lemma mem_closedInterior_tri (T : Triangle ℝ ℝ²) (r α β : ℝ) (hr : r ≠ 0) (p : ℝ²) :
    p ∈ (tri T r α β hr).closedInterior ↔
      ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ p = bary T (r * x + α) (r * y + β) := by
  have himg : (tri T r α β hr).closedInterior = scaleMap r (cc T r α β) '' T.closedInterior :=
    Simplex.setInterior_map _ T (scaleMap_injective hr _)
  rw [himg]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, y, hx, hy, hxy, rfl⟩ := (mem_closedInterior_iff T q).1 hq
    exact ⟨x, y, hx, hy, hxy, scaleMap_bary T r α β x y⟩
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    exact ⟨bary T x y, (mem_closedInterior_iff T _).2 ⟨x, y, hx, hy, hxy, rfl⟩,
      scaleMap_bary T r α β x y⟩

lemma mem_interior_tri (T : Triangle ℝ ℝ²) (r α β : ℝ) (hr : r ≠ 0) (p : ℝ²) :
    p ∈ (tri T r α β hr).interior ↔
      ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x + y < 1 ∧ p = bary T (r * x + α) (r * y + β) := by
  have himg : (tri T r α β hr).interior = scaleMap r (cc T r α β) '' T.interior :=
    Simplex.setInterior_map _ T (scaleMap_injective hr _)
  rw [himg]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, y, hx, hy, hxy, rfl⟩ := (mem_interior_iff T q).1 hq
    exact ⟨x, y, hx, hy, hxy, scaleMap_bary T r α β x y⟩
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    exact ⟨bary T x y, (mem_interior_iff T _).2 ⟨x, y, hx, hy, hxy, rfl⟩,
      scaleMap_bary T r α β x y⟩

lemma tri_congruent (T : Triangle ℝ ℝ²) {r r' : ℝ} (α β α' β' : ℝ) (hr : r ≠ 0) (hr' : r' ≠ 0)
    (h : |r| = |r'|) : (tri T r α β hr).points ≅ (tri T r' α' β' hr').points := by
  intro i j
  simp only [tri, Simplex.map_points, Function.comp_apply, edist_dist, dist_scaleMap, h]

/-- The statement with the pieces indexed by pairs. -/
lemma cut_pairs {n : ℕ} (hn : n ≠ 0) (T : Triangle ℝ ℝ²) :
    ∃ Ts : Fin n × Fin n → Triangle ℝ ℝ²,
      (∀ i j, (Ts i).points ≅ (Ts j).points) ∧
        Pairwise (fun i j ↦ Disjoint (Ts i).interior (Ts j).interior) ∧
        ⋃ i, (Ts i).closedInterior = T.closedInterior := by
  refine ⟨fun k ↦ tri T (rr n k.1 k.2) (aa n k.1 k.2) (bb n k.1 k.2) (rr_ne_zero hn _ _),
    ?_, ?_, ?_⟩
  · intro k l
    exact tri_congruent T _ _ _ _ _ _ (by rw [abs_rr, abs_rr])
  · intro k l hkl
    rw [Set.disjoint_left]
    intro p hp hp'
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := (mem_interior_tri T _ _ _ _ p).1 hp
    obtain ⟨s', t', hs', ht', hst', hp''⟩ := (mem_interior_tri T _ _ _ _ _).1 hp'
    obtain ⟨e1, e2⟩ := bary_inj T hp''
    obtain ⟨d1, d2⟩ := disj hn hs ht hst hs' ht' hst' e1 e2
    exact hkl (Prod.ext (Fin.ext d1) (Fin.ext d2))
  · ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := (mem_closedInterior_tri T _ _ _ _ p).1 hk
      obtain ⟨i1, i2, i3⟩ := inside hn k.1.isLt k.2.isLt hs ht hst
      exact (mem_closedInterior_iff T _).2 ⟨_, _, i1, i2, i3, rfl⟩
    · intro hp
      obtain ⟨x, y, hx, hy, hxy, rfl⟩ := (mem_closedInterior_iff T p).1 hp
      obtain ⟨a, b, ha, hb, s, t, hs, ht, hst, hx', hy'⟩ := cover hn hx hy hxy
      refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_⟩
      exact (mem_closedInterior_tri T _ _ _ _ _).2 ⟨s, t, hs, ht, hst, by rw [hx', hy']⟩

end Erdos633Sq

end Kako.Geometry.Unit06

namespace Kako.Geometry.Unit06.Original633

open Affine
open scoped Congruent EuclideanGeometry

variable {n : ℕ} {T : Triangle ℝ ℝ²}

variable (n T) in
/-- A triangle is `n`-cuttable if it can be decomposed into `n` congruent triangles. -/
def IsCuttable : Prop :=
  ∃ Ts : Fin n → Triangle ℝ ℝ²,
    (∀ i j, (Ts i).points ≅ (Ts j).points) ∧
      Pairwise (fun i j ↦ Disjoint (Ts i).interior (Ts j).interior) ∧
      ⋃ i, (Ts i).closedInterior = T.closedInterior

private theorem IsCuttable.ne_zero (hcut : IsCuttable n T) : n ≠ 0 := by
  rintro rfl
  obtain ⟨Ts, -, -, hcover⟩ := hcut
  exact T.nonempty_closedInterior.ne_empty (by simpa using hcover.symm)

private theorem cuttable_sq (hn : n ≠ 0) : IsCuttable (n ^ 2) T := by
  obtain ⟨Ts, hcong, hdisj, hcover⟩ := Erdos633Sq.cut_pairs hn T
  let e : Fin (n ^ 2) ≃ Fin n × Fin n := (finCongr (sq n)).trans finProdFinEquiv.symm
  refine ⟨fun k ↦ Ts (e k), fun i j ↦ hcong _ _, ?_, ?_⟩
  · intro i j hij
    exact hdisj (fun h ↦ hij (e.injective h))
  · rw [← hcover]
    exact e.surjective.iUnion_comp (fun k ↦ (Ts k).closedInterior)

/-- A triangle whose side lengths and angles are linearly independent over the
integers is cuttable into exactly the positive square numbers of congruent pieces. -/
lemma isCuttable_iff_isSquare_of_linearIndependent
    (hTsides : LinearIndependent ℤ
      ![dist (T.points 0) (T.points 1),
        dist (T.points 1) (T.points 2),
        dist (T.points 2) (T.points 0)])
    (hTangles : LinearIndependent ℤ
      ![∠ (T.points 0) (T.points 1) (T.points 2),
        ∠ (T.points 1) (T.points 2) (T.points 0),
        ∠ (T.points 2) (T.points 0) (T.points 1)]) :
    IsCuttable n T ↔ n ≠ 0 ∧ IsSquare n := by
  constructor
  · intro hcut
    refine ⟨hcut.ne_zero, ?_⟩
    obtain ⟨Ts, hcong, hdisj, hcover⟩ := hcut
    obtain ⟨t, ht, hscale⟩ :=
      AngleRigidity.common_scale_of_congruent_tiling hTangles hcong hdisj hcover
    have harea := sq_scale_eq_card_of_triangle_tiling T Ts hdisj hcover ht hscale
    choose σ hσ using hscale
    let tiles := fun k => (Ts k).reindex (σ k).symm
    have htilesDisj : Pairwise fun k l => Disjoint (tiles k).interior (tiles l).interior := by
      intro k l hkl
      simpa only [tiles, Simplex.interior_reindex] using hdisj hkl
    have htilesCover : ⋃ k, (tiles k).closedInterior = T.closedInterior := by
      simpa only [tiles, Simplex.closedInterior_reindex] using hcover
    have hedgeScale (k : Fin n) (j : Fin 3) :
        dist (T.points j) (T.points (j + 1)) =
          t * dist ((tiles k).points j) ((tiles k).points (j + 1)) := by
      simpa only [tiles, Simplex.reindex_points, Function.comp_apply, Equiv.symm_symm]
        using hσ k j (j + 1)
    obtain ⟨M, hM⟩ := BoundaryEdges.exists_boundary_matrix T tiles t htilesDisj htilesCover hedgeScale
    have hsides : (fun j : Fin 3 => dist (T.points j) (T.points (j + 1))) =
        ![dist (T.points 0) (T.points 1), dist (T.points 1) (T.points 2),
          dist (T.points 2) (T.points 0)] := by
      funext j
      fin_cases j <;> rfl
    exact square_of_three_boundary_lengths M _ (by rwa [hsides]) harea hM
  · rintro ⟨hn, hsq⟩
    obtain ⟨k, rfl⟩ := (isSquare_iff_exists_sq n).mp hsq
    exact cuttable_sq (by intro h; subst k; exact hn (by simp))

#print axioms isCuttable_iff_isSquare_of_linearIndependent

end Kako.Geometry.Unit06.Original633
