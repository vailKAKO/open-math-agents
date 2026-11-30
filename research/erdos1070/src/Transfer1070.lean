import Averaging1070
import CertificateStatement

/-!
The moment-to-bound calculation is adapted from the accepted reduction of
Erdős 1070(ii) by @ysanatomic (blob 1b3afa07eecf34c31a870360417687eda1ee244a).
It retains both coefficients of the Dúcz–Varga certificate.
-/

namespace Unit08.Erdos1070

/-- A guaranteed finite independence density is bounded by the coefficient ratio. -/
theorem density_le_of_certificate {d n : ℤ} (cert : NumericalCertificate d n)
    {density : ℝ} (hdensity : density ≤ 1)
    (hLarge : ∀ X : Finset ℂ, ∃ B ⊆ X, density * (X.card : ℝ) ≤ B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, dist x y ≠ 1) :
    density ≤ (d : ℝ) / (n : ℝ) := by
  classical
  obtain ⟨p, C, hCongruent, _, hn, hDual⟩ := cert
  let N : ℝ := n
  let D : ℝ := d
  have hN : 0 < N := by
    change (0 : ℝ) < (n : ℝ)
    exact_mod_cast hn
  by_contra! hlt
  have hgap : 0 < N * density - D := by
    have hprod := (div_lt_iff₀ hN).mp (show D / N < density from hlt)
    simpa only [mul_comm density N] using sub_pos.mpr hprod
  let W : ℝ := (C.map fun r ↦ |(r.1 : ℝ)|).sum
  have hW : 0 ≤ W := by
    change 0 ≤ (C.map fun r ↦ |(r.1 : ℝ)|).sum
    apply List.sum_nonneg
    intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _
  let ε := (N * density - D) / (N + W + 1)
  have hTotal : 0 < N + W + 1 := by linarith
  have hε : 0 < ε := div_pos hgap hTotal
  obtain ⟨μ, hμ, hmass, hzero, hroot, hshape⟩ :=
    exists_complex_moments p C 0 hCongruent hdensity hLarge ε hε
  let moment (S : Finset (Fin 29)) : ℝ := ∑ I, if S ⊆ I then μ I else 0
  let contribution (r : ℤ × Finset (Fin 29) × Finset (Fin 29)) (I : Finset (Fin 29)) :=
    (r.1 : ℝ) * ((if r.2.1 ⊆ I then μ I else 0) - (if r.2.2 ⊆ I then μ I else 0))
  have hPoint (I : Finset (Fin 29)) :
      N * (if ({0} : Finset (Fin 29)) ⊆ I then μ I else 0) ≤
        D * μ I + (C.map fun r ↦ contribution r I).sum := by
    by_cases hI : ∀ i ∈ I, ∀ j ∈ I, dist (p i) (p j) ≠ 1
    · have hr : N * (if 0 ∈ I then (1 : ℝ) else 0) ≤ D +
          (C.map fun r ↦ (r.1 : ℝ) * ((if r.2.1 ⊆ I then 1 else 0) -
                                               (if r.2.2 ⊆ I then 1 else 0))).sum := by
        have hi := (Int.cast_le (R := ℝ)).mpr (hDual I hI)
        simpa only [N, D, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_list_sum,
          List.map_map, Function.comp_def, apply_ite (fun x : ℤ ↦ (x : ℝ)),
          Int.cast_one, Int.cast_zero, Int.cast_ofNat] using hi
      have hmul := mul_le_mul_of_nonneg_right hr (hμ I)
      rw [add_mul, ← List.sum_map_mul_right] at hmul
      simpa only [List.map_map, Function.comp_def, mul_assoc, sub_mul, ite_mul, one_mul,
        zero_mul, contribution, Finset.singleton_subset_iff] using hmul
    · simp [hzero I hI, contribution]
  have hSwap (L : List (ℤ × Finset (Fin 29) × Finset (Fin 29))) :
      ∑ I, (L.map fun r ↦ contribution r I).sum =
        (L.map fun r ↦ (r.1 : ℝ) * (moment r.2.1 - moment r.2.2)).sum := by
    induction L with
    | nil => simp
    | cons r L ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
      congr 1
      simp [contribution, moment, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]
  have hAvg :
      N * moment {0} ≤ D + (C.map fun r ↦ (r.1 : ℝ) * (moment r.2.1 - moment r.2.2)).sum := by
    have hm := Finset.sum_le_sum (fun I (_ : I ∈ (Finset.univ : Finset (Finset (Fin 29)))) ↦ hPoint I)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hmass, mul_one, hSwap] at hm
    exact hm
  have hErr :
      (C.map fun r ↦ (r.1 : ℝ) * (moment r.2.1 - moment r.2.2)).sum ≤ W * ε := by
    unfold W
    rw [← List.sum_map_mul_right]
    refine List.sum_le_sum ?_
    intro r hr
    calc
      (r.1 : ℝ) * (moment r.2.1 - moment r.2.2)
          ≤ |(r.1 : ℝ) * (moment r.2.1 - moment r.2.2)| := le_abs_self _
      _ = |(r.1 : ℝ)| * |moment r.2.1 - moment r.2.2| := abs_mul _ _
      _ ≤ |(r.1 : ℝ)| * ε := mul_le_mul_of_nonneg_left (hshape r hr) (abs_nonneg _)
  have hBound : (N + W) * ε < N * density - D := by
    dsimp [ε]
    rw [← mul_div_assoc, div_lt_iff₀ hTotal, mul_comm (N + W)]
    exact mul_lt_mul_of_pos_left (by linarith) hgap
  have hm : N * (density - ε) ≤ N * moment {0} := mul_le_mul_of_nonneg_left hroot hN.le
  linarith

end Unit08.Erdos1070

#print axioms Unit08.Erdos1070.density_le_of_certificate
