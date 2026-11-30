import OMAReductions.R_Erdos1043_erdos_1043_variants_weak_R1
import Mathlib

/-!
# Finite polygonal enclosure at logarithmic capacity at most one

Pommerenke, *Einige Sätze über die Kapazität ebener Mengen* (1960),
Satz 2, pp. 147–149, DOI 10.1007/BF01360168, supplies the annular
length estimate. See also Theorem 7 of his 1961 application to complex
polynomials, DOI 10.1307/mmj/1028998561.

The proof constructs a polynomial sublevel from the registered distance
product directly. The area bound is reused from @kintonc's PR #2790.
Counterclockwise lifts of a regular circle are closed along their
monodromy cycles. Lagrange interpolation computes the sum of their
contour integrals, which ensures that the hull interiors cover the
strict sublevel. Ordered sampling gives the registered polygon witnesses.
-/

noncomputable section

section

/-
# Monic polynomial approximation from the native distance product

A greedily chosen tuple would violate the growth budget if every monic
root product of positive degree exceeded its degree-normalized radius
somewhere on the set. This supplies the polynomial input for Pommerenke's
enclosure argument directly from the exact reduction hypothesis.
-/

open Finset Filter Polynomial Set

namespace Erdos1043CoverInput

/-- The growth premise in the registered enclosure hypothesis. The cutoff
may depend on the constant, and each tuple may repeat points. -/
def PairProductBudget (K : Set ℂ) : Prop :=
  ∀ c : ℝ, 1 < c → ∀ᶠ n : ℕ in atTop,
    ∀ z : Fin n → ℂ, (∀ i, z i ∈ K) →
      (∏ i, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖) ≤ c ^ (n ^ 2)

private noncomputable def distanceProduct {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖

private theorem product_over_all_pairs {n : ℕ} (z : Fin n → ℂ) :
    distanceProduct z = ∏ i, ∏ j, if i < j then ‖z j - z i‖ else 1 := by
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

private theorem distanceProduct_cons {n : ℕ} (x : ℂ) (z : Fin n → ℂ) :
    distanceProduct (Fin.cons x z) = (∏ i, ‖x - z i‖) * distanceProduct z := by
  rw [product_over_all_pairs, product_over_all_pairs]
  have hs (i : Fin n) : (0 : Fin (n + 1)) < i.succ := Nat.succ_pos _
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ite_false,
    one_mul, hs, ite_true, Fin.not_lt_zero, Fin.succ_lt_succ_iff]
  congr 1
  exact Finset.prod_congr rfl fun _ _ => norm_sub_rev _ _

/-- Every positive radius margin admits a positive-degree monic polynomial
bounded on the entire set. The constant in this formulation is the fourth
power of the growth constant used for the single chosen tuple size. -/
theorem exists_monic_of_pair_product {K : Set ℂ} (hK : PairProductBudget K)
    {c : ℝ} (hc : 1 < c) :
    ∃ f : ℂ[X], f.Monic ∧ 0 < f.natDegree ∧
      ∀ x ∈ K, ‖f.eval x‖ ≤ (c ^ 4) ^ f.natDegree := by
  classical
  rcases Set.eq_empty_or_nonempty K with rfl | ⟨x₀, hx₀⟩
  · exact ⟨X, monic_X, by simp, by simp⟩
  by_contra missing
  have extend {k : ℕ} (z : Fin k → ℂ) (hk : 0 < k) :
      ∃ x ∈ K, (c ^ 4) ^ k < ∏ i, ‖x - z i‖ := by
    let f : ℂ[X] := ∏ i, (X - C (z i))
    have mono : f.Monic := monic_prod_X_sub_C z univ
    have degree : f.natDegree = k := by
      unfold f
      rw [natDegree_prod_of_monic univ (fun i => X - C (z i))
        (fun i _ => monic_X_sub_C (z i))]
      simp
    have eval_norm (x : ℂ) : ‖f.eval x‖ = ∏ i, ‖x - z i‖ := by
      simp [f, eval_prod]
    by_contra! h
    refine missing ⟨f, mono, degree ▸ hk, fun x hx => ?_⟩
    rw [eval_norm, degree]
    exact h x hx
  have grow (k : ℕ) :
      ∃ z : Fin (k + 1) → ℂ, (∀ i, z i ∈ K) ∧
        (c ^ 4) ^ (k * (k + 1)) ≤ (distanceProduct z) ^ 2 := by
    induction k with
    | zero =>
        exact ⟨fun _ => x₀, fun _ => hx₀, by simp [distanceProduct]⟩
    | succ k IH =>
        obtain ⟨z, hz, hprod⟩ := IH
        obtain ⟨x, hx, hnew⟩ := extend z (Nat.succ_pos _)
        refine ⟨Fin.cons x z, ?_, ?_⟩
        · exact Fin.cases (by simpa using hx) (fun i => by simpa using hz i)
        · have exponent : (k + 1) * (k + 1 + 1) = (k + 1) * 2 + k * (k + 1) := by
            ring
          rw [distanceProduct_cons, mul_pow, exponent, pow_add, pow_mul]
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) hnew.le _) hprod
            (by positivity) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hK c hc)
  let k := N + 2
  obtain ⟨z, hz, lower⟩ := grow k
  have upper := hN (k + 1) (by dsimp [k]; omega) z hz
  have hlow : c ^ (4 * (k * (k + 1))) ≤ (distanceProduct z) ^ 2 := by
    rwa [pow_mul]
  have hupp : (distanceProduct z) ^ 2 ≤ c ^ ((k + 1) ^ 2 * 2) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) upper _
  have exponents : (k + 1) ^ 2 * 2 < 4 * (k * (k + 1)) := calc
    (k + 1) ^ 2 * 2 = (2 * (k + 1)) * (k + 1) := by ring
    _ < (4 * k) * (k + 1) := Nat.mul_lt_mul_of_pos_right (by dsimp [k]; omega) (by omega)
    _ = 4 * (k * (k + 1)) := by ring
  exact (pow_lt_pow_right₀ hc exponents).not_ge (hlow.trans hupp)

/-- The degree-normalized radius used for the enclosure has concrete slack. -/
theorem strict_lemniscate_of_pair_product {K : Set ℂ} (hK : PairProductBudget K) :
    ∃ f : ℂ[X], f.Monic ∧ 0 < f.natDegree ∧
      K ⊆ {x | ‖f.eval x‖ < (20001 / 20000 : ℝ) ^ f.natDegree} := by
  obtain ⟨f, mono, deg, bound⟩ :=
    exists_monic_of_pair_product hK (c := 100001 / 100000) (by norm_num)
  refine ⟨f, mono, deg, fun x hx => (bound x hx).trans_lt ?_⟩
  exact pow_lt_pow_left₀ (by norm_num : (100001 / 100000 : ℝ) ^ 4 < 20001 / 20000)
    (by positivity) deg.ne'

end Erdos1043CoverInput

end

section

/- Finite-hull sampling and the exact polygonal-enclosure consumer. -/

open Finset Filter Polynomial Set

namespace Erdos1043CoverInput

/-- The literal finite polygon conclusion, with its length budget exposed. -/
def PolygonCover (K : Set ℂ) (L : ℝ) : Prop :=
  ∃ (m : ℕ) (n : Fin m → ℕ) (v : Fin m → ℕ → ℂ),
    (∀ i, v i (n i) = v i 0) ∧ K ⊆ ⋃ i, convexHull ℝ (v i '' Set.Iic (n i)) ∧
      (∑ i, ∑ j ∈ Finset.range (n i), ‖v i (j + 1) - v i j‖) ≤ L

/-- A finite compact input permits one zero-length polygon per point. -/
theorem finite_polygon_cover {K : Set ℂ} (hK : K.Finite) : PolygonCover K 0 := by
  classical
  let := hK.fintype
  let e := (Fintype.equivFin K).symm
  refine ⟨Fintype.card K, fun _ => 0, fun i _ => (e i).val, fun _ => rfl, ?_, by simp⟩
  intro x hx
  refine mem_iUnion.mpr ⟨e.symm ⟨x, hx⟩, subset_convexHull ℝ _ ?_⟩
  exact ⟨0, by simp, by simp⟩

theorem empty_polygon_cover : PolygonCover (∅ : Set ℂ) 0 :=
  finite_polygon_cover Set.finite_empty

/-- Finite patterns satisfy the literal distance-product premise, even when
their points are far apart. A sufficiently long tuple has a repeated entry. -/
theorem finite_pair_product_budget {K : Set ℂ} (hK : K.Finite) : PairProductBudget K := by
  classical
  let := hK.fintype
  intro c hc
  refine eventually_atTop.mpr ⟨Fintype.card K + 1, ?_⟩
  intro n hn z hz
  let pick (i : Fin n) : K := ⟨z i, hz i⟩
  have hni : ¬ Function.Injective pick := by
    intro hinj
    have hcard := Fintype.card_le_of_injective pick hinj
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨i, j, hij, heq⟩ : ∃ i j, i ≠ j ∧ z i = z j := by
    by_contra! hinj
    exact hni (fun i j h => by_contra fun h' => hinj i j h' (congrArg Subtype.val h))
  have vanished {i j : Fin n} (hlt : i < j) (heq : z i = z j) :
      (∏ i, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖) = 0 := by
    apply Finset.prod_eq_zero (mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt)
    simp [heq]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [vanished hlt heq]
    positivity
  · rw [vanished hgt heq.symm]
    positivity

/-- Every point of a hull's interior is in the interior of the hull of
a finite subset of the original set. -/
theorem exists_finite_interior_hull {S : Set ℂ} {x : ℂ}
    (hx : x ∈ interior (convexHull ℝ S)) :
    ∃ F : Finset ℂ, (F : Set ℂ) ⊆ S ∧ x ∈ interior (convexHull ℝ (F : Set ℂ)) := by
  classical
  obtain ⟨b, hxb, hb⟩ :=
    exists_mem_interior_convexHull_affineBasis (mem_interior_iff_mem_nhds.mp hx)
  have points (i : Fin (Module.finrank ℝ ℂ + 1)) :
      ∃ F : Finset ℂ, (F : Set ℂ) ⊆ S ∧ b i ∈ convexHull ℝ (F : Set ℂ) := by
    have hbi : b i ∈ convexHull ℝ S := hb (subset_convexHull ℝ _ (mem_range_self i))
    rw [convexHull_eq_union_convexHull_finite_subsets, mem_iUnion₂] at hbi
    obtain ⟨F, hF, hFb⟩ := hbi
    exact ⟨F, hF, hFb⟩
  choose F hFS hFb using points
  let G := univ.biUnion F
  have hGS : (G : Set ℂ) ⊆ S := by
    intro z hz
    obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hz
    exact hFS i hzi
  have hGb : Set.range b ⊆ convexHull ℝ (G : Set ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact convexHull_mono (fun _ h => Finset.mem_biUnion.mpr ⟨i, mem_univ i, h⟩) (hFb i)
  exact ⟨G, hGS, interior_mono (convexHull_min hGb (convex_convexHull ℝ _)) hxb⟩

/-- Hull interiors of finitely many traces cover a compact set with hulls of
finite samples from those same traces. -/
theorem finite_hulls_cover_of_interiors {K : Set ℂ} (hK : IsCompact K) {m : ℕ}
    (S : Fin m → Set ℂ) (hcover : K ⊆ ⋃ i, interior (convexHull ℝ (S i))) :
    ∃ F : Fin m → Finset ℂ, (∀ i, (F i : Set ℂ) ⊆ S i) ∧
      K ⊆ ⋃ i, convexHull ℝ (F i : Set ℂ) := by
  classical
  let I := Σ i : Fin m, {F : Finset ℂ // (F : Set ℂ) ⊆ S i}
  let U (a : I) : Set ℂ := interior (convexHull ℝ (a.2.val : Set ℂ))
  have hU : K ⊆ ⋃ a, U a := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨F, hF, hFin⟩ := exists_finite_interior_hull hi
    exact mem_iUnion.mpr ⟨⟨i, F, hF⟩, hFin⟩
  obtain ⟨A, hA⟩ := hK.elim_finite_subcover U (fun _ => isOpen_interior) hU
  let F (i : Fin m) := (A.filter fun a => a.1 = i).biUnion fun a => a.2.val
  refine ⟨F, ?_, ?_⟩
  · intro i x hx
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
    rw [← (mem_filter.mp ha).2]
    exact a.2.property hxa
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hA hx)
    refine mem_iUnion.mpr ⟨a.1, convexHull_mono ?_ (interior_subset hxa)⟩
    intro y hy
    exact Finset.mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩, hy⟩

theorem pommerenke_constant_slack : 2 * Real.pi * Real.sqrt (Real.exp 1) < 10.36 := by
  have hs : Real.sqrt (Real.exp 1) < (1.648722 : ℝ) := by
    apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1.648722)).mpr
    exact Real.exp_one_lt_d9.trans (by norm_num)
  calc
    2 * Real.pi * Real.sqrt (Real.exp 1) ≤ 2 * (3.141593 : ℝ) * 1.648722 := by
      gcongr
      exact Real.pi_lt_d6.le
    _ < 10.36 := by norm_num

end Erdos1043CoverInput

end

section

/- Ordered finite samples of closed curves preserve their variation budget. -/

open Finset Set Polynomial
open scoped ENNReal

namespace Erdos1043CoverInput

/-- A finite subset of a closed trace is included among vertices of a closed
polygon whose chord sum is bounded by the variation of the trace. -/
theorem polygon_samples (γ : ℝ → ℂ) (hclosed : γ 1 = γ 0)
    (F : Finset ℂ) (hF : (F : Set ℂ) ⊆ γ '' Icc (0 : ℝ) 1) :
    ∃ (n : ℕ) (v : ℕ → ℂ), v n = v 0 ∧
      (F : Set ℂ) ⊆ v '' Set.Iic n ∧
      ENNReal.ofReal (∑ j ∈ Finset.range n, ‖v (j + 1) - v j‖) ≤
        eVariationOn γ (Icc (0 : ℝ) 1) := by
  classical
  have times (x : {x : ℂ // x ∈ F}) :
      ∃ t ∈ Icc (0 : ℝ) 1, γ t = x.val := hF x.property
  choose s hs hγ using times
  let T : Finset ℝ := insert 0 (insert 1 (univ.image s))
  have h0 : (0 : ℝ) ∈ T := by simp [T]
  have h1 : (1 : ℝ) ∈ T := by simp [T]
  have hInterval : (T : Set ℝ) ⊆ Icc 0 1 := by
    intro t ht
    change t ∈ T at ht
    simp only [T, Finset.mem_insert, Finset.mem_image] at ht
    rcases ht with rfl | rfl | ⟨x, _, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hs x
  have hCard : 0 < T.card := Finset.card_pos.mpr ⟨0, h0⟩
  let n := T.card - 1
  have hSize : T.card = n + 1 := by
    dsimp [n]
    omega
  let e : Fin (n + 1) ≃o T := T.orderIsoOfFin hSize
  let u (j : ℕ) : ℝ := if hj : j < n + 1 then (e ⟨j, hj⟩).val else 0
  let v (j : ℕ) : ℂ := γ (u j)
  have hu (j : ℕ) (hj : j ≤ n) : u j = (e ⟨j, Nat.lt_succ_of_le hj⟩).val := by
    simp only [u, dif_pos (Nat.lt_succ_of_le hj)]
  have hu_mem (j : ℕ) (hj : j ≤ n) : u j ∈ Icc (0 : ℝ) 1 := by
    rw [hu j hj]
    exact hInterval (e _).property
  have hu_mono : MonotoneOn u (Set.Iic n) := by
    intro i hi j hj hij
    rw [hu i hi, hu j hj]
    exact e.monotone hij
  have first : u 0 = 0 := by
    have h : (e 0).val ≤ (e (e.symm ⟨0, h0⟩)).val := e.monotone (Fin.zero_le _)
    rw [e.apply_symm_apply] at h
    exact le_antisymm (by simpa [hu 0 (Nat.zero_le n)] using h)
      (hu_mem 0 (Nat.zero_le n)).1
  have last : u n = 1 := by
    have h : (e (e.symm ⟨1, h1⟩)).val ≤ (e (Fin.last n)).val :=
      e.monotone (Fin.le_last _)
    rw [e.apply_symm_apply] at h
    have hlast : u n = (e (Fin.last n)).val := hu n le_rfl
    exact le_antisymm (hu_mem n le_rfl).2 (hlast ▸ h)
  refine ⟨n, v, by simpa only [v, first, last] using hclosed, ?_, ?_⟩
  · intro x hx
    let tx : T := ⟨s ⟨x, hx⟩, by simp [T]⟩
    let j := e.symm tx
    have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    refine ⟨j.val, hj, ?_⟩
    change γ (u j.val) = x
    rw [hu _ hj]
    change γ ((e j).val) = x
    rw [show e j = tx from e.apply_symm_apply tx]
    exact hγ ⟨x, hx⟩
  · have hsum := eVariationOn.sum_le_of_monotoneOn_Iic (f := γ) hu_mono hu_mem
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    simpa only [v, edist_dist, dist_eq_norm] using hsum

/-- Compact sets covered by the hull interiors of closed traces admit
literal polygons with the same total variation budget. -/
theorem polygon_cover_of_loop_families {K : Set ℂ} (hK : IsCompact K) {L : ℝ}
    (hL : 0 ≤ L) {m : ℕ} (γ : Fin m → ℝ → ℂ) (hclosed : ∀ i, γ i 1 = γ i 0)
    (hcover : K ⊆ ⋃ i, interior (convexHull ℝ (γ i '' Icc (0 : ℝ) 1)))
    (hLength : (∑ i, eVariationOn (γ i) (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal L) :
    PolygonCover K L := by
  obtain ⟨F, hF, hKcover⟩ :=
    finite_hulls_cover_of_interiors hK (fun i => γ i '' Icc (0 : ℝ) 1) hcover
  choose n v closed contains variation using
    fun i => polygon_samples (γ i) (hclosed i) (F i) (hF i)
  refine ⟨m, n, v, closed, hKcover.trans (iUnion_mono fun i => convexHull_mono (contains i)), ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff hL).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  exact (Finset.sum_le_sum fun i _ => variation i).trans hLength

/-- The remaining analytic theorem is a degree-independent total variation
bound for closed loops enclosing a polynomial sublevel by their hull interiors. -/
theorem native_H1_of_closed_loop_bound
    (enclose : ∀ f : ℂ[X], f.Monic → 0 < f.natDegree →
      ∃ (m : ℕ) (γ : Fin m → ℝ → ℂ), (∀ i, γ i 1 = γ i 0) ∧
        {x | ‖f.eval x‖ < (20001 / 20000 : ℝ) ^ f.natDegree} ⊆
          (⋃ i, interior (convexHull ℝ (γ i '' Icc (0 : ℝ) 1))) ∧
        (∑ i, eVariationOn (γ i) (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal (10.36 * (20001 / 20000))) :
    OMA.R_Erdos1043_erdos_1043_variants_weak_R1.H1 := by
  intro K hK hbudget
  obtain ⟨f, mono, hdegree, hsub⟩ := strict_lemniscate_of_pair_product hbudget
  obtain ⟨m, γ, closed, cover, variation⟩ := enclose f mono hdegree
  obtain ⟨m', n, v, loop, covers, length⟩ := polygon_cover_of_loop_families
    hK (by positivity) γ closed (hsub.trans cover) variation
  exact ⟨m', n, v, loop, covers, length.trans (by norm_num)⟩

end Erdos1043CoverInput

end

section

/-
# Pólya's area bound on closed degree-normalized lemniscates

Mathlib imports and the PolyaProof section are verbatim from @kintonc,
upstream PR #2790, blob b5a51e472a73c7aec6dc029b9ae580a071f606eb.
The final theorem specializes the scaled bound to levels R^d.
-/

namespace Erdos1043Polya

section PolyaProof

open MeasureTheory Polynomial Pointwise

private lemma real_det_mulLeft (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  have h0 : Complex.basisOneI 0 = 1 := by simp [Complex.coe_basisOneI]
  have h1 : Complex.basisOneI 1 = Complex.I := by simp [Complex.coe_basisOneI]
  have hrepr : ∀ v : ℂ, (Complex.basisOneI.repr v) 0 = v.re ∧ (Complex.basisOneI.repr v) 1 = v.im := by
    intro v
    have hv : v = v.re • Complex.basisOneI 0 + v.im • Complex.basisOneI 1 := by
      simp [h0, h1, Complex.real_smul, Complex.re_add_im]
    conv_lhs => rw [hv]
    simp
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI]
  rw [Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply]
  have hmap : ∀ x : ℂ, (((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).toLinearMap) x = x * c :=
    fun _ => rfl
  rw [hmap, hmap, h0, h1, one_mul, (hrepr c).1, (hrepr c).2, (hrepr (Complex.I * c)).1, (hrepr (Complex.I * c)).2]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma polya_scaled {m : ℕ} (hm : 1 ≤ m)
    (ih : ∀ (q : Polynomial ℂ), q.Monic → q.natDegree = m →
      volume {w : ℂ | ‖q.eval w‖ < 1} ≤ ENNReal.ofReal Real.pi)
    (q : Polynomial ℂ) (hq_monic : q.Monic) (hq_deg : q.natDegree = m)
    {R : ℝ} (hR : 0 < R) :
    volume {w : ℂ | ‖q.eval w‖ < R} ≤ ENNReal.ofReal (Real.pi * R ^ (2 / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  let c : ℝ := R ^ (1 / (m : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hR _
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc_pow : c ^ m = R := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, one_div_mul_cancel hm_ne, Real.rpow_one]
  have hcc_ne : (c : ℂ)⁻¹ ^ m ≠ 0 := pow_ne_zero m (inv_ne_zero (Complex.ofReal_ne_zero.mpr hc_ne))
  let q_sc : Polynomial ℂ := C ((c : ℂ)⁻¹ ^ m) * q.comp (C (c : ℂ) * X)
  have hcx_deg : (C (c : ℂ) * X).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X (c : ℂ) (Complex.ofReal_ne_zero.mpr hc_ne)
  have hcx_lc : (C (c : ℂ) * X).leadingCoeff = (c : ℂ) :=
    leadingCoeff_C_mul_X (c : ℂ)
  have hcomp_lc : (q.comp (C (c : ℂ) * X)).leadingCoeff = (c : ℂ) ^ m := by
    rw [leadingCoeff_comp (by rw [hcx_deg]; exact one_ne_zero)]
    rw [hq_monic.leadingCoeff, hq_deg, hcx_lc, one_mul]
  have hcomp_deg : (q.comp (C (c : ℂ) * X)).natDegree = m := by
    rw [natDegree_comp, hq_deg, hcx_deg, mul_one]
  have hqsc_monic : q_sc.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hcomp_lc, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero m (Complex.ofReal_ne_zero.mpr hc_ne))]
  have hqsc_deg : q_sc.natDegree = m := by
    rw [natDegree_C_mul hcc_ne, hcomp_deg]
  have hset : {w : ℂ | ‖q.eval w‖ < R} = c • {u : ℂ | ‖q_sc.eval u‖ < 1} := by
    ext w
    simp only [Set.mem_smul_set_iff_inv_smul_mem₀ hc_ne, Set.mem_ofPred_eq]
    have heval : q_sc.eval (c⁻¹ • w) = (c : ℂ)⁻¹ ^ m * q.eval w := by
      simp only [q_sc, eval_mul, eval_C, eval_comp, eval_X]
      congr 2
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_ne,
        Complex.ofReal_one, one_mul]
    rw [heval, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
      inv_pow, hc_pow, inv_mul_lt_iff₀ hR, mul_one]
  rw [hset, Measure.addHaar_smul volume c]
  have h_finrank : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  rw [h_finrank, abs_of_nonneg (sq_nonneg c)]
  calc
    ENNReal.ofReal (c ^ 2) * volume {u : ℂ | ‖q_sc.eval u‖ < 1}
      ≤ ENNReal.ofReal (c ^ 2) * ENNReal.ofReal Real.pi :=
        mul_le_mul_of_nonneg_left (ih q_sc hqsc_monic hqsc_deg) bot_le
    _ = ENNReal.ofReal (Real.pi * R ^ (2 / (m : ℝ))) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg c), mul_comm (c ^ 2)]
        congr 2
        dsimp [c]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, Nat.cast_ofNat, one_div_mul_eq_div]

private lemma polya_scaled_le {m : ℕ} (hm : 1 ≤ m)
    (ih : ∀ (q : Polynomial ℂ), q.Monic → q.natDegree = m →
      volume {w : ℂ | ‖q.eval w‖ < 1} ≤ ENNReal.ofReal Real.pi)
    (q : Polynomial ℂ) (hq_monic : q.Monic) (hq_deg : q.natDegree = m)
    {R : ℝ} (hR : 0 ≤ R) :
    volume {w : ℂ | ‖q.eval w‖ ≤ R} ≤ ENNReal.ofReal (Real.pi * R ^ (2 / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hle : ∀ k : ℕ, volume {w : ℂ | ‖q.eval w‖ ≤ R} ≤
      ENNReal.ofReal (Real.pi * (R + 1 / ((k : ℝ) + 1)) ^ (2 / (m : ℝ))) := by
    intro k
    have hk : 0 < R + 1 / ((k : ℝ) + 1) := add_pos_of_nonneg_of_pos hR (by positivity)
    refine (measure_mono (fun w hw => ?_)).trans (polya_scaled hm ih q hq_monic hq_deg hk)
    exact lt_of_le_of_lt hw (lt_add_of_pos_right R (by positivity))
  have htend : Filter.Tendsto
      (fun k : ℕ => ENNReal.ofReal (Real.pi * (R + 1 / ((k : ℝ) + 1)) ^ (2 / (m : ℝ))))
      Filter.atTop (nhds (ENNReal.ofReal (Real.pi * R ^ (2 / (m : ℝ))))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    refine Filter.Tendsto.const_mul Real.pi ?_
    refine (Real.continuous_rpow_const (show (0 : ℝ) ≤ 2 / (m : ℝ) by positivity)).continuousAt.tendsto.comp ?_
    have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hle)

private lemma lintegral_deriv_sq_le {n : ℕ} (hn : 2 ≤ n)
    (p : Polynomial ℂ) (hp_monic : p.Monic) (hp_deg : p.natDegree = n) :
    ∫⁻ w in {w : ℂ | ‖p.eval w‖ < 1}, ENNReal.ofReal (‖p.derivative.eval w‖ ^ 2) ∂volume ≤
      ENNReal.ofReal ((n : ℝ) * Real.pi) := by
  let E : Set ℂ := {w : ℂ | ‖p.eval w‖ < 1}
  let S_crit : Set ℂ := {w : ℂ | p.derivative.eval w = 0}
  let U : Set ℂ := E \ S_crit
  have hn_ne : n ≠ 0 := by omega
  have hp_deriv_ne : p.derivative ≠ 0 := by
    intro h0
    have hcoeff : p.derivative.coeff (n - 1) = 0 := by rw [h0, coeff_zero]
    have hnm : n - 1 + 1 = n := by omega
    have hnm_c : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hnm
    rw [coeff_derivative, hnm, ← hp_deg, hp_monic.coeff_natDegree, one_mul] at hcoeff
    rw [hp_deg, hnm_c] at hcoeff
    exact absurd hcoeff (Nat.cast_ne_zero.mpr hn_ne)
  have hS_fin : S_crit.Finite := by
    refine (p.derivative.roots.toFinset.finite_toSet).subset fun w hw => ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp_deriv_ne, IsRoot]
    exact hw
  have hS_zero : volume S_crit = 0 := hS_fin.measure_zero volume
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_norm.comp p.continuous) continuous_const).sdiff
      (isClosed_eq p.derivative.continuous continuous_const)
  have hE_ae : U =ᵐ[volume] E := by
    change ∀ᵐ w ∂volume, (w ∈ U) = (w ∈ E)
    rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) hS_zero
    simp only [Set.mem_ofPred_eq, eq_iff_iff] at hw
    by_contra hnot
    exact hw ⟨fun h => h.1, fun h => ⟨h, hnot⟩⟩
  rw [← Measure.restrict_congr_set hE_ae]
  by_cases hU_empty : U = ∅
  · rw [hU_empty, Measure.restrict_empty, lintegral_zero_measure]
    exact bot_le
  have h_loc : ∀ w : U, ∃ (e : OpenPartialHomeomorph ℂ ℂ),
      w.1 ∈ e.source ∧ e.source ⊆ U ∧ (∀ z, e z = p.eval z) := by
    intro ⟨w, hw⟩
    have hw_ne : p.derivative.eval w ≠ 0 := hw.2
    let f' : ℂ ≃L[ℝ] ℂ :=
      { toFun := fun z => p.derivative.eval w * z
        map_add' := fun x y => mul_add _ x y
        map_smul' := fun r x => by simp [Complex.real_smul]; ring
        invFun := fun z => (p.derivative.eval w)⁻¹ * z
        left_inv := fun z => by simp [hw_ne]
        right_inv := fun z => by simp [hw_ne]
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    have hf'_eq : (f' : ℂ →L[ℝ] ℂ) =
        (ContinuousLinearMap.toSpanSingleton ℂ (p.derivative.eval w)).restrictScalars ℝ := by
      ext z
      simp [f', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    have hderiv : HasStrictFDerivAt (fun z => p.eval z) (f' : ℂ →L[ℝ] ℂ) w := by
      rw [hf'_eq]
      exact (p.hasStrictDerivAt w).hasStrictFDerivAt.restrictScalars ℝ
    let e0 := hderiv.toOpenPartialHomeomorph (fun z => p.eval z)
    let e := e0.restrOpen U hU_open
    refine ⟨e, ?_, ?_, ?_⟩
    · exact ⟨hderiv.mem_toOpenPartialHomeomorph_source, hw⟩
    · exact fun z hz => hz.2
    · intro z
      rfl
  choose e he_mem he_sub he_fun using h_loc
  obtain ⟨T, hT_count, hT_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun w : U => (e w).source)
      (fun w => (e w).open_source)
  have hT_ne : T.Nonempty := by
    obtain ⟨w0, hw0⟩ := Set.nonempty_iff_ne_empty.mpr hU_empty
    have hmem : w0 ∈ ⋃ w : U, (e w).source := Set.mem_iUnion.mpr ⟨⟨w0, hw0⟩, he_mem ⟨w0, hw0⟩⟩
    rw [← hT_cov] at hmem
    obtain ⟨w1, hw1, _⟩ := Set.mem_iUnion₂.mp hmem
    exact ⟨w1, hw1⟩
  obtain ⟨g, hg_surj⟩ := hT_count.exists_surjective hT_ne
  let B : ℕ → Set ℂ := fun k => (e (g k).1).source
  have hB_open : ∀ k, IsOpen (B k) := fun k => (e (g k).1).open_source
  have hB_cov : ⋃ k, B k = U := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun k => he_sub (g k).1
    · intro z hz
      have hmem : z ∈ ⋃ w : U, (e w).source := Set.mem_iUnion.mpr ⟨⟨z, hz⟩, he_mem ⟨z, hz⟩⟩
      rw [← hT_cov] at hmem
      obtain ⟨w1, hw1, hzw1⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨k, hk⟩ := hg_surj ⟨w1, hw1⟩
      exact Set.mem_iUnion.mpr ⟨k, by simpa [B, hk] using hzw1⟩
  let Uk : ℕ → Set ℂ := disjointed B
  have hUk_meas : ∀ k, MeasurableSet (Uk k) :=
    MeasurableSet.disjointed fun k => (hB_open k).measurableSet
  have hUk_disj : Pairwise (Function.onFun Disjoint Uk) := disjoint_disjointed B
  have hUk_cov : ⋃ k, Uk k = U := (iUnion_disjointed).trans hB_cov
  have hUk_sub_B : ∀ k, Uk k ⊆ B k := fun k => disjointed_subset B k
  have hUk_sub_E : ∀ k, Uk k ⊆ E := fun k => (hUk_sub_B k).trans ((he_sub (g k).1).trans Set.sdiff_subset)
  have himg_meas : ∀ k, MeasurableSet ((fun z => p.eval z) '' Uk k) := by
    intro k
    have himg : (fun z => p.eval z) '' Uk k = (e (g k).1).target ∩ (e (g k).1).symm ⁻¹' Uk k := by
      ext u
      constructor
      · rintro ⟨z, hz, rfl⟩
        dsimp only
        rw [← he_fun (g k).1 z]
        have hz_src : z ∈ (e (g k).1).source := hUk_sub_B k hz
        exact ⟨(e (g k).1).map_source hz_src, by simpa [(e (g k).1).left_inv hz_src] using hz⟩
      · rintro ⟨hu_tgt, hu_pre⟩
        refine ⟨(e (g k).1).symm u, hu_pre, ?_⟩
        dsimp only
        rw [← he_fun (g k).1 ((e (g k).1).symm u)]
        exact (e (g k).1).right_inv hu_tgt
    rw [himg]
    have hsub_meas : MeasurableSet (((e (g k).1).target.domRestrict (e (g k).1).symm) ⁻¹' Uk k) :=
      (continuousOn_iff_continuous_domRestrict.mp (e (g k).1).continuousOn_symm).measurable (hUk_meas k)
    have heq_img : (e (g k).1).target ∩ (e (g k).1).symm ⁻¹' Uk k =
        Subtype.val '' (((e (g k).1).target.domRestrict (e (g k).1).symm) ⁻¹' Uk k) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.domRestrict_apply]
      constructor
      · rintro ⟨hu_tgt, hu_pre⟩
        exact ⟨⟨u, hu_tgt⟩, hu_pre, rfl⟩
      · rintro ⟨⟨v, hv⟩, hv_pre, rfl⟩
        exact ⟨hv, hv_pre⟩
    rw [heq_img]
    exact (MeasurableEmbedding.subtype_coe (e (g k).1).open_target.measurableSet).measurableSet_image.mpr hsub_meas
  have himg_vol : ∀ k, volume ((fun z => p.eval z) '' Uk k) =
      ∫⁻ w in Uk k, ENNReal.ofReal (‖p.derivative.eval w‖ ^ 2) ∂volume := by
    intro k
    have hinj : Set.InjOn (fun z => p.eval z) (Uk k) := by
      intro x hx y hy hxy
      apply (e (g k).1).injOn (hUk_sub_B k hx) (hUk_sub_B k hy)
      simpa only [he_fun (g k).1] using hxy
    have hf' : ∀ x ∈ Uk k, HasFDerivWithinAt (fun z => p.eval z)
        ((ContinuousLinearMap.toSpanSingleton ℂ (p.derivative.eval x)).restrictScalars ℝ) (Uk k) x :=
      fun x _ => ((p.hasStrictDerivAt x).hasStrictFDerivAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
    have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (hUk_meas k) hf' hinj (fun _ => (1 : ENNReal))
    simp only [mul_one, setLIntegral_one] at hjac
    rw [hjac]
    refine setLIntegral_congr_fun (hUk_meas k) (fun w _ => ?_)
    rw [real_det_mulLeft, abs_of_nonneg (sq_nonneg _)]
  have hsum_eq : ∫⁻ w in U, ENNReal.ofReal (‖p.derivative.eval w‖ ^ 2) ∂volume =
      ∑' k, ∫⁻ u in Metric.ball (0 : ℂ) 1, ((fun z => p.eval z) '' Uk k).indicator 1 u ∂volume := by
    rw [← hUk_cov, lintegral_iUnion hUk_meas hUk_disj]
    refine tsum_congr fun k => ?_
    have hsub : (fun z => p.eval z) '' Uk k ⊆ Metric.ball (0 : ℂ) 1 := by
      rintro u ⟨w, hw, rfl⟩
      have hwE : ‖p.eval w‖ < 1 := hUk_sub_E k hw
      simpa [Metric.mem_ball, dist_zero_right] using hwE
    rw [← himg_vol k, setLIntegral_indicator (himg_meas k)]
    simp only [Pi.one_apply, setLIntegral_one]
    rw [Set.inter_eq_left.mpr hsub]
  have htsum := lintegral_tsum (μ := volume.restrict (Metric.ball (0 : ℂ) 1))
    (f := fun k u => ((fun z => p.eval z) '' Uk k).indicator (1 : ℂ → ENNReal) u)
    (fun k => (measurable_const.indicator (himg_meas k)).aemeasurable)
  rw [hsum_eq, ← htsum]
  have hpt : ∀ u : ℂ, ∑' k, ((fun z => p.eval z) '' Uk k).indicator (1 : ℂ → ENNReal) u ≤ (n : ENNReal) := by
    intro u
    classical
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    let F' := F.filter fun k => u ∈ (fun z => p.eval z) '' Uk k
    have hsum_F : ∑ k ∈ F, ((fun z => p.eval z) '' Uk k).indicator (1 : ℂ → ENNReal) u =
        (F'.card : ENNReal) := by
      simp only [Set.indicator_apply, Pi.one_apply, ← Finset.sum_filter, F', Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [hsum_F]
    norm_cast
    have hex : ∀ k : ℕ, k ∈ F' → ∃ w ∈ Uk k, p.eval w = u := by
      intro k hk
      exact (Finset.mem_filter.mp hk).2
    choose w hw_mem hw_eval using fun k (hk : k ∈ F') => hex k hk
    have hpcu_ne : p - C u ≠ 0 := by
      intro h0
      have hdeg : (p - C u).natDegree = 0 := by rw [h0, natDegree_zero]
      have hdeg2 : (p - C u).natDegree = n := by
        rw [natDegree_sub_C, hp_deg]
      omega
    have hinj_w : Set.InjOn (fun k : F' => w k.1 k.2) Set.univ := by
      rintro ⟨k1, hk1⟩ _ ⟨k2, hk2⟩ _ heq
      by_contra hne
      have hk_ne : k1 ≠ k2 := fun h => hne (Subtype.ext h)
      have hdisj := hUk_disj hk_ne
      dsimp only at heq
      exact Set.disjoint_left.mp hdisj (hw_mem k1 hk1) (heq ▸ hw_mem k2 hk2)
    let S_roots : Finset ℂ := F'.attach.image fun k => w k.1 k.2
    have hcard_eq : S_roots.card = F'.card := by
      rw [Finset.card_image_of_injOn (fun x _ y _ h => hinj_w trivial trivial h), Finset.card_attach]
    rw [← hcard_eq]
    have hsub : S_roots ⊆ (p - C u).roots.toFinset := by
      intro z hz
      obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hz
      simp only [Multiset.mem_toFinset, mem_roots hpcu_ne, IsRoot, eval_sub, eval_C, sub_eq_zero]
      exact hw_eval k hk
    calc
      S_roots.card ≤ (p - C u).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (p - C u).roots.card := Multiset.toFinset_card_le _
      _ ≤ (p - C u).natDegree := Polynomial.card_roots' _
      _ = n := by rw [natDegree_sub_C, hp_deg]
  calc
    ∫⁻ u in Metric.ball (0 : ℂ) 1, ∑' k, ((fun z => p.eval z) '' Uk k).indicator 1 u ∂volume
      ≤ ∫⁻ _ in Metric.ball (0 : ℂ) 1, (n : ENNReal) ∂volume := setLIntegral_mono_ae' measurableSet_ball
          (ae_of_all _ fun u _ => hpt u)
    _ = (n : ENNReal) * volume (Metric.ball (0 : ℂ) 1) := by simp
    _ = ENNReal.ofReal ((n : ℝ) * Real.pi) := by
        rw [Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
          ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]
        rfl

private lemma polya_monic (n : ℕ) (hn : 1 ≤ n) :
    ∀ (p : Polynomial ℂ), p.Monic → p.natDegree = n →
      volume {w : ℂ | ‖p.eval w‖ < 1} ≤ ENNReal.ofReal Real.pi := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hp_monic hp_deg
    by_cases hn1 : n = 1
    · subst hn1
      let c0 : ℂ := p.coeff 0
      have hp1 : p.coeff 1 = 1 := by rw [← hp_deg, hp_monic.coeff_natDegree]
      have hp_eq : p = X + C c0 := by
        ext k
        rcases k with _ | _ | k
        · simp [c0]
        · simp [hp1]
        · simp [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 2), coeff_X]
      have hset : {w : ℂ | ‖p.eval w‖ < 1} = Metric.ball (-c0) 1 := by
        ext w
        change ‖p.eval w‖ < 1 ↔ dist w (-c0) < 1
        rw [Complex.dist_eq, sub_neg_eq_add, hp_eq, eval_add, eval_X, eval_C]
      rw [hset, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul]
      exact le_of_eq (ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le).symm
    have hn2 : 2 ≤ n := by omega
    let m : ℕ := n - 1
    have hm1 : 1 ≤ m := by omega
    have hm_lt : m < n := by omega
    have hm_add : (m : ℝ) + 1 = (n : ℝ) := by
      norm_cast
      omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let E : Set ℂ := {w : ℂ | ‖p.eval w‖ < 1}
    have hE_meas : MeasurableSet E :=
      (isOpen_lt (continuous_norm.comp p.continuous) continuous_const).measurableSet
    have hE_lt_top : volume E < ⊤ := by
      let C0 : ℝ := ∑ i ∈ Finset.range n, ‖p.coeff i‖
      let R0 : ℝ := max 1 (1 + C0)
      have hsub : E ⊆ Metric.ball (0 : ℂ) R0 := by
        intro w hw
        by_contra hnot
        simp only [Metric.mem_ball, dist_zero_right, not_lt] at hnot
        have hw1 : 1 ≤ ‖w‖ := le_trans (le_max_left 1 (1 + C0)) hnot
        have hwC : 1 + C0 ≤ ‖w‖ := le_trans (le_max_right 1 (1 + C0)) hnot
        have hp_eval : p.eval w = w ^ n + ∑ i ∈ Finset.range n, p.coeff i * w ^ i := by
          rw [eval_eq_sum_range, Finset.sum_range_succ, hp_deg, ← hp_deg,
            hp_monic.coeff_natDegree, one_mul, add_comm]
        have hsum_le : ∑ i ∈ Finset.range n, ‖p.coeff i * w ^ i‖ ≤ C0 * ‖w‖ ^ m := by
          calc
            ∑ i ∈ Finset.range n, ‖p.coeff i * w ^ i‖
              = ∑ i ∈ Finset.range n, ‖p.coeff i‖ * ‖w‖ ^ i := by
                refine Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_pow]
            _ ≤ ∑ i ∈ Finset.range n, ‖p.coeff i‖ * ‖w‖ ^ m := by
                refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                exact pow_le_pow_right₀ hw1 (by rw [Finset.mem_range] at hi; omega)
            _ = C0 * ‖w‖ ^ m := by rw [← Finset.sum_mul]
        have htri : 1 ≤ ‖p.eval w‖ := by
          calc
            1 ≤ ‖w‖ ^ m := one_le_pow₀ hw1
            _ = ‖w‖ ^ n - (‖w‖ - 1) * ‖w‖ ^ m := by
                rw [show n = m + 1 by omega, pow_succ']
                ring
            _ ≤ ‖w‖ ^ n - C0 * ‖w‖ ^ m := by
                refine sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (norm_nonneg w) m)) _
            _ ≤ ‖w ^ n‖ - ‖∑ i ∈ Finset.range n, p.coeff i * w ^ i‖ := by
                rw [norm_pow]
                exact sub_le_sub_left ((norm_sum_le _ _).trans hsum_le) _
            _ ≤ ‖w ^ n + ∑ i ∈ Finset.range n, p.coeff i * w ^ i‖ := by
                simpa using norm_sub_norm_le (w ^ n) (-(∑ i ∈ Finset.range n, p.coeff i * w ^ i))
            _ = ‖p.eval w‖ := by rw [hp_eval]
        exact (not_le_of_gt hw) htri
      exact (measure_mono hsub).trans_lt
        (by rw [Complex.volume_ball]; exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top)
    let V : ℝ := (volume E).toReal
    have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
    have hV_eq : ENNReal.ofReal V = volume E := ENNReal.ofReal_toReal hE_lt_top.ne
    let q : Polynomial ℂ := C ((n : ℂ)⁻¹) * p.derivative
    have hmn : m + 1 = n := by omega
    have hn_ne : n ≠ 0 := by omega
    have hp_n : p.coeff n = 1 := by rw [← hp_deg, hp_monic.coeff_natDegree]
    have hq_deg : q.natDegree = m := by
      have hn_c : (n : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn_ne)
      rw [natDegree_C_mul hn_c]
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · exact (natDegree_derivative_le p).trans (by rw [hp_deg])
      · rw [coeff_derivative, hmn, hp_n, one_mul,
          show (m : ℂ) + 1 = (n : ℂ) by exact_mod_cast hmn]
        exact (Nat.cast_ne_zero (R := ℂ)).mpr hn_ne
    have hq_monic : q.Monic := by
      rw [Monic, leadingCoeff, hq_deg, coeff_C_mul, coeff_derivative, hmn, hp_n, one_mul,
        show (m : ℂ) + 1 = (n : ℂ) by exact_mod_cast hmn]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_ne)
    have h_layer : ∫⁻ w in E, ENNReal.ofReal (‖q.eval w‖ ^ 2) ∂volume =
        ∫⁻ s in Set.Ioi (0 : ℝ), volume (E ∩ {w : ℂ | s < ‖q.eval w‖ ^ 2}) ∂volume := by
      have h_eq := MeasureTheory.lintegral_eq_lintegral_meas_lt (volume.restrict E)
        (ae_of_all _ fun _ => sq_nonneg _)
        ((continuous_norm.comp q.continuous).pow 2).aemeasurable
      dsimp only [Function.comp_apply] at h_eq
      rw [h_eq]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      rw [Measure.restrict_apply]
      · rw [Set.inter_comm]
      · exact (isOpen_lt continuous_const ((continuous_norm.comp q.continuous).pow 2)).measurableSet
    have h_s_lb : ∀ s : ℝ, 0 < s →
        ENNReal.ofReal (V - Real.pi * s ^ (1 / (m : ℝ))) ≤
          volume (E ∩ {w : ℂ | s < ‖q.eval w‖ ^ 2}) := by
      intro s hs
      have hcov : E ⊆ (E ∩ {w : ℂ | s < ‖q.eval w‖ ^ 2}) ∪ {w : ℂ | ‖q.eval w‖ ≤ Real.sqrt s} := by
        intro w hw
        by_cases hlt : s < ‖q.eval w‖ ^ 2
        · exact Or.inl ⟨hw, hlt⟩
        · refine Or.inr ?_
          rw [not_lt] at hlt
          exact Real.le_sqrt_of_sq_le hlt
      have hmeas_add : volume E ≤
          volume (E ∩ {w : ℂ | s < ‖q.eval w‖ ^ 2}) + volume {w : ℂ | ‖q.eval w‖ ≤ Real.sqrt s} :=
        (measure_mono hcov).trans (measure_union_le _ _)
      have hq_le : volume {w : ℂ | ‖q.eval w‖ ≤ Real.sqrt s} ≤
          ENNReal.ofReal (Real.pi * s ^ (1 / (m : ℝ))) := by
        have hsqrt := polya_scaled_le hm1 (ih m hm_lt hm1) q hq_monic hq_deg (Real.sqrt_nonneg s)
        refine hsqrt.trans_eq ?_
        congr 2
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
        congr 1
        ring
      rw [ENNReal.ofReal_sub _ (mul_nonneg Real.pi_pos.le (Real.rpow_nonneg hs.le _)), hV_eq]
      exact tsub_le_iff_right.mpr (hmeas_add.trans (add_le_add_right hq_le _))
    let S : ℝ := (V / Real.pi) ^ m
    have hS_nn : 0 ≤ S := pow_nonneg (div_nonneg hV_nn Real.pi_pos.le) m
    let f : ℝ → ℝ := fun s => V - Real.pi * s ^ (1 / (m : ℝ))
    have hf_cont : Continuous f :=
      continuous_const.sub (continuous_const.mul (Real.continuous_rpow_const (by positivity)))
    have hf_nn : ∀ s ∈ Set.Ioc (0 : ℝ) S, 0 ≤ f s := by
      intro s ⟨hs0, hsS⟩
      dsimp [f]
      have hpow : s ^ (1 / (m : ℝ)) ≤ V / Real.pi := by
        calc
          s ^ (1 / (m : ℝ)) ≤ S ^ (1 / (m : ℝ)) :=
            Real.rpow_le_rpow hs0.le hsS (by positivity)
          _ = V / Real.pi := by
            dsimp [S]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hV_nn Real.pi_pos.le),
              mul_one_div_cancel hm_pos.ne', Real.rpow_one]
      linarith [mul_le_mul_of_nonneg_left hpow Real.pi_pos.le,
        mul_div_cancel₀ V Real.pi_pos.ne']
    have h_int_lb : ENNReal.ofReal (V ^ n / ((n : ℝ) * Real.pi ^ m)) ≤
        ∫⁻ w in E, ENNReal.ofReal (‖q.eval w‖ ^ 2) ∂volume := by
      have hint_val : ∫ s in (0 : ℝ)..S, f s = V ^ n / ((n : ℝ) * Real.pi ^ m) := by
        have h1 : ∫ _ in (0 : ℝ)..S, V = V * S := by simp [mul_comm]
        have h2 : ∫ s in (0 : ℝ)..S, Real.pi * s ^ (1 / (m : ℝ)) =
            Real.pi * (S ^ (1 / (m : ℝ) + 1) / (1 / (m : ℝ) + 1)) := by
          have hexp_pos : (0 : ℝ) < 1 / (m : ℝ) + 1 := by positivity
          have hexp_gt : (-1 : ℝ) < 1 / (m : ℝ) := by linarith
          rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hexp_gt)]
          rw [Real.zero_rpow hexp_pos.ne', sub_zero]
        have hsub : ∫ s in (0 : ℝ)..S, (V - Real.pi * s ^ (1 / (m : ℝ))) =
            (∫ _ in (0 : ℝ)..S, V) - ∫ s in (0 : ℝ)..S, Real.pi * s ^ (1 / (m : ℝ)) :=
          intervalIntegral.integral_sub intervalIntegrable_const
            ((continuous_const.mul (Real.continuous_rpow_const (by positivity))).intervalIntegrable 0 S)
        change ∫ s in (0 : ℝ)..S, (V - Real.pi * s ^ (1 / (m : ℝ))) = _
        rw [hsub, h1, h2]
        have hS_pow : S ^ (1 / (m : ℝ) + 1) = S * (V / Real.pi) := by
          rw [Real.rpow_add' hS_nn (by positivity), Real.rpow_one]
          dsimp [S]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hV_nn Real.pi_pos.le),
            mul_one_div_cancel hm_pos.ne', Real.rpow_one, mul_comm]
        rw [hS_pow]
        have hexp : (1 / (m : ℝ) + 1) = (n : ℝ) / (m : ℝ) := by
          field_simp
          linarith
        rw [hexp]
        have hVS : V * S = V ^ n / Real.pi ^ m := by
          dsimp [S]
          rw [div_pow, show n = m + 1 by omega, pow_succ']
          ring
        calc
          V * S - Real.pi * (S * (V / Real.pi) / ((n : ℝ) / (m : ℝ)))
            = V * S * (1 - (m : ℝ) / (n : ℝ)) := by
                field_simp [Real.pi_pos.ne', hn_pos.ne', hm_pos.ne']
          _ = V * S / (n : ℝ) := by
                have h1mn : 1 - (m : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
                  field_simp
                  linarith
                rw [h1mn, mul_one_div]
          _ = V ^ n / ((n : ℝ) * Real.pi ^ m) := by
                rw [hVS, div_div, mul_comm (Real.pi ^ m) (n : ℝ)]
      rw [← hint_val, intervalIntegral.integral_of_le hS_nn]
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_cont.integrableOn_Ioc
        (ae_restrict_of_forall_mem measurableSet_Ioc hf_nn)]
      rw [h_layer]
      refine le_trans ?_ (lintegral_mono_set (fun _ hx => hx.1 : Set.Ioc 0 S ⊆ Set.Ioi 0))
      exact setLIntegral_mono_ae' measurableSet_Ioc
        (ae_of_all _ fun s hs => h_s_lb s hs.1)
    have h_comb : ENNReal.ofReal ((n : ℝ) * V ^ n / Real.pi ^ m) ≤
        ENNReal.ofReal ((n : ℝ) * Real.pi) := by
      have h_mul : ∫⁻ w in E, ENNReal.ofReal (‖p.derivative.eval w‖ ^ 2) ∂volume =
          ENNReal.ofReal ((n : ℝ) ^ 2) * ∫⁻ w in E, ENNReal.ofReal (‖q.eval w‖ ^ 2) ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun hE_meas fun w _ => ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg (n : ℝ))]
        congr 1
        have hq_eval : q.eval w = (n : ℂ)⁻¹ * p.derivative.eval w := by
          simp [q]
        rw [hq_eval, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
        field_simp [hn_pos.ne']
      calc
        ENNReal.ofReal ((n : ℝ) * V ^ n / Real.pi ^ m)
          = ENNReal.ofReal ((n : ℝ) ^ 2) * ENNReal.ofReal (V ^ n / ((n : ℝ) * Real.pi ^ m)) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg (n : ℝ))]
            congr 1
            field_simp [hn_pos.ne']
        _ ≤ ENNReal.ofReal ((n : ℝ) ^ 2) * ∫⁻ w in E, ENNReal.ofReal (‖q.eval w‖ ^ 2) ∂volume :=
            mul_le_mul_of_nonneg_left h_int_lb bot_le
        _ = ∫⁻ w in E, ENNReal.ofReal (‖p.derivative.eval w‖ ^ 2) ∂volume := h_mul.symm
        _ ≤ ENNReal.ofReal ((n : ℝ) * Real.pi) :=
            lintegral_deriv_sq_le hn2 p hp_monic hp_deg
    have h_real : (n : ℝ) * V ^ n / Real.pi ^ m ≤ (n : ℝ) * Real.pi :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hn_pos.le Real.pi_pos.le)).mp h_comb
    have h_pow : V ^ n ≤ Real.pi ^ n := by
      have hpi_m : 0 < Real.pi ^ m := pow_pos Real.pi_pos m
      have h1 : (n : ℝ) * V ^ n ≤ (n : ℝ) * (Real.pi ^ m * Real.pi) := by
        rw [← mul_assoc, mul_comm ((n : ℝ) * Real.pi ^ m) Real.pi]
        have h2 := (div_le_iff₀ hpi_m).mp h_real
        linarith
      rw [← pow_succ, hmn] at h1
      exact le_of_mul_le_mul_left h1 hn_pos
    have hV_le : V ≤ Real.pi :=
      le_of_pow_le_pow_left₀ (by omega) Real.pi_pos.le h_pow
    rw [← hV_eq]
    exact ENNReal.ofReal_le_ofReal hV_le

end PolyaProof

open MeasureTheory Polynomial

/-- The closed sublevel at a normalized positive radius has area at most π R². -/
theorem closed_area_bound (p : ℂ[X]) (hp : p.Monic) (hd : 0 < p.natDegree)
    {R : ℝ} (hR : 0 < R) :
    volume {z | ‖p.eval z‖ ≤ R ^ p.natDegree} ≤ ENNReal.ofReal (Real.pi * R ^ 2) := by
  have h := polya_scaled_le (m := p.natDegree) hd (polya_monic p.natDegree hd)
    p hp rfl (R := R ^ p.natDegree) (pow_nonneg hR.le _)
  have hn : (p.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have expEq : (R ^ p.natDegree) ^ (2 / (p.natDegree : ℝ)) = R ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, mul_comm, div_mul_cancel₀ _ hn]
    norm_num
  rwa [expEq] at h

end Erdos1043Polya

end

section

/- Common definitions for the polynomial lemniscate argument. -/

open Finset Polynomial
open scoped ENNReal

namespace Erdos1043Lemniscate

/-- A circle of regular values for the polynomial. -/
def RegularRadius (p : ℂ[X]) (radius : ℝ) : Prop :=
  ∀ z : ℂ, ‖p.eval z‖ = radius → p.derivative.eval z ≠ 0

/-- The circle parameter, with one turn on the unit time interval. -/
noncomputable def circleValue (radius t : ℝ) : ℂ :=
  circleMap (0 : ℂ) radius (2 * Real.pi * t)

/-- Reciprocal Jacobian summed over the distinct points of a polynomial fiber.
At a critical point the inverse norm is set to zero. -/
noncomputable def inverseJacobianSum (p : ℂ[X]) (w : ℂ) : ℝ≥0∞ := by
  classical
  exact ∑ z ∈ (p - C w).roots.toFinset,
    ENNReal.ofReal ((‖p.derivative.eval z‖⁻¹) ^ 2)

end Erdos1043Lemniscate

end

section

/-
# The reciprocal Jacobian on polynomial fibers

The real determinant computation and local chart construction are adapted from
@kintonc's proof of Pólya's inequality, open-math-agents PR #2790,
Git blob b5a51e472a73c7aec6dc029b9ae580a071f606eb.
-/

open MeasureTheory Polynomial Set
open scoped ENNReal

namespace Erdos1043Lemniscate

private lemma real_det_mulLeft (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  have h0 : Complex.basisOneI 0 = 1 := by simp [Complex.coe_basisOneI]
  have h1 : Complex.basisOneI 1 = Complex.I := by simp [Complex.coe_basisOneI]
  have hrepr : ∀ v : ℂ, (Complex.basisOneI.repr v) 0 = v.re ∧ (Complex.basisOneI.repr v) 1 = v.im := by
    intro v
    have hv : v = v.re • Complex.basisOneI 0 + v.im • Complex.basisOneI 1 := by
      simp [h0, h1, Complex.real_smul, Complex.re_add_im]
    conv_lhs => rw [hv]
    simp
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI]
  rw [Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply]
  have hmap : ∀ x : ℂ, (((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).toLinearMap) x = x * c :=
    fun _ => rfl
  rw [hmap, hmap, h0, h1, one_mul, (hrepr c).1, (hrepr c).2, (hrepr (Complex.I * c)).1, (hrepr (Complex.I * c)).2]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private structure RegularPartition (p : ℂ[X]) where
  chart : ℕ → OpenPartialHomeomorph ℂ ℂ
  piece : ℕ → Set ℂ
  chart_eq_eval : ∀ k z, chart k z = p.eval z
  measurableSet_piece : ∀ k, MeasurableSet (piece k)
  subset_source : ∀ k, piece k ⊆ (chart k).source
  disjoint : Pairwise (Function.onFun Disjoint piece)
  cover : (⋃ k, piece k) = {z | p.derivative.eval z ≠ 0}

private lemma exists_regular_partition {p : ℂ[X]} (hdeg : 0 < p.natDegree) :
    Nonempty (RegularPartition p) := by
  let U : Set ℂ := {z | p.derivative.eval z ≠ 0}
  have hU_open : IsOpen U := (isClosed_eq p.derivative.continuous continuous_const).isOpen_compl
  have hfinite : {z : ℂ | p.derivative.eval z = 0}.Finite :=
    Polynomial.finite_setOfPred_isRoot (Polynomial.derivative_ne_zero.mpr hdeg.ne')
  have hU_empty : U ≠ ∅ := hfinite.infinite_compl.nonempty.ne_empty
  have h_loc : ∀ w : U, ∃ (e : OpenPartialHomeomorph ℂ ℂ),
      w.1 ∈ e.source ∧ e.source ⊆ U ∧ (∀ z, e z = p.eval z) := by
    intro ⟨w, hw⟩
    have hw_ne : p.derivative.eval w ≠ 0 := hw
    let f' : ℂ ≃L[ℝ] ℂ :=
      { toFun := fun z => p.derivative.eval w * z
        map_add' := fun x y => mul_add _ x y
        map_smul' := fun r x => by simp [Complex.real_smul]; ring
        invFun := fun z => (p.derivative.eval w)⁻¹ * z
        left_inv := fun z => by simp [hw_ne]
        right_inv := fun z => by simp [hw_ne]
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    have hf'_eq : (f' : ℂ →L[ℝ] ℂ) =
        (ContinuousLinearMap.toSpanSingleton ℂ (p.derivative.eval w)).restrictScalars ℝ := by
      ext z
      simp [f', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    have hderiv : HasStrictFDerivAt (fun z => p.eval z) (f' : ℂ →L[ℝ] ℂ) w := by
      rw [hf'_eq]
      exact (p.hasStrictDerivAt w).hasStrictFDerivAt.restrictScalars ℝ
    let e0 := hderiv.toOpenPartialHomeomorph (fun z => p.eval z)
    let e := e0.restrOpen U hU_open
    refine ⟨e, ?_, ?_, ?_⟩
    · exact ⟨hderiv.mem_toOpenPartialHomeomorph_source, hw⟩
    · exact fun z hz => hz.2
    · intro z
      rfl
  choose e he_mem he_sub he_fun using h_loc
  obtain ⟨T, hT_count, hT_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun w : U => (e w).source)
      (fun w => (e w).open_source)
  have hT_ne : T.Nonempty := by
    obtain ⟨w0, hw0⟩ := Set.nonempty_iff_ne_empty.mpr hU_empty
    have hmem : w0 ∈ ⋃ w : U, (e w).source := Set.mem_iUnion.mpr ⟨⟨w0, hw0⟩, he_mem ⟨w0, hw0⟩⟩
    rw [← hT_cov] at hmem
    obtain ⟨w1, hw1, _⟩ := Set.mem_iUnion₂.mp hmem
    exact ⟨w1, hw1⟩
  obtain ⟨g, hg_surj⟩ := hT_count.exists_surjective hT_ne
  let B : ℕ → Set ℂ := fun k => (e (g k).1).source
  have hB_open : ∀ k, IsOpen (B k) := fun k => (e (g k).1).open_source
  have hB_cov : ⋃ k, B k = U := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun k => he_sub (g k).1
    · intro z hz
      have hmem : z ∈ ⋃ w : U, (e w).source := Set.mem_iUnion.mpr ⟨⟨z, hz⟩, he_mem ⟨z, hz⟩⟩
      rw [← hT_cov] at hmem
      obtain ⟨w1, hw1, hzw1⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨k, hk⟩ := hg_surj ⟨w1, hw1⟩
      exact Set.mem_iUnion.mpr ⟨k, by simpa [B, hk] using hzw1⟩
  let Uk : ℕ → Set ℂ := disjointed B
  have hUk_meas : ∀ k, MeasurableSet (Uk k) :=
    MeasurableSet.disjointed fun k => (hB_open k).measurableSet
  have hUk_disj : Pairwise (Function.onFun Disjoint Uk) := disjoint_disjointed B
  have hUk_cov : ⋃ k, Uk k = U := (iUnion_disjointed).trans hB_cov
  have hUk_sub_B : ∀ k, Uk k ⊆ B k := fun k => disjointed_subset B k
  exact ⟨⟨fun k => e (g k).1, Uk, fun k => he_fun (g k).1, hUk_meas, hUk_sub_B,
    hUk_disj, hUk_cov⟩⟩

private noncomputable def rootWeight (p : ℂ[X]) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((‖p.derivative.eval z‖⁻¹) ^ 2)

private lemma measurable_rootWeight (p : ℂ[X]) : Measurable (rootWeight p) :=
  (p.derivative.continuous.norm.measurable.inv.pow_const 2).ennreal_ofReal

namespace RegularPartition

variable {p : ℂ[X]} (c : RegularPartition p)

private lemma regular {k : ℕ} {z : ℂ} (hz : z ∈ c.piece k) : p.derivative.eval z ≠ 0 := by
  change z ∈ {z | p.derivative.eval z ≠ 0}
  rw [← c.cover]
  exact Set.mem_iUnion.mpr ⟨k, hz⟩

private lemma injOn (k : ℕ) : Set.InjOn p.eval (c.piece k) := by
  intro x hx y hy hxy
  apply (c.chart k).injOn (c.subset_source k hx) (c.subset_source k hy)
  simpa only [c.chart_eq_eval] using hxy

private lemma inverse_eval {k : ℕ} {z : ℂ} (hz : z ∈ c.piece k) :
    (c.chart k).symm (p.eval z) = z := by
  rw [← c.chart_eq_eval k z]
  exact (c.chart k).left_inv (c.subset_source k hz)

private lemma measurableSet_image (k : ℕ) : MeasurableSet (p.eval '' c.piece k) :=
  (c.measurableSet_piece k).image_of_continuousOn_injOn p.continuous.continuousOn (c.injOn k)

private noncomputable def branchWeight (k : ℕ) : ℂ → ℝ≥0∞ :=
  (p.eval '' c.piece k).indicator (fun w => rootWeight p ((c.chart k).symm w))

private lemma measurable_branchWeight (k : ℕ) : Measurable (c.branchWeight k) := by
  have hsub : p.eval '' c.piece k ⊆ (c.chart k).target := by
    rintro _ ⟨z, hz, rfl⟩
    change p.eval z ∈ (c.chart k).target
    rw [← c.chart_eq_eval k z]
    exact (c.chart k).map_source (c.subset_source k hz)
  have hc := continuousOn_iff_continuous_domRestrict.mp ((c.chart k).continuousOn_symm.mono hsub)
  refine measurable_of_restrict_of_restrict_compl (c.measurableSet_image k) ?_ ?_
  · have heq : (p.eval '' c.piece k).domRestrict (c.branchWeight k) =
        rootWeight p ∘ (p.eval '' c.piece k).domRestrict (c.chart k).symm := by
      funext w
      simp only [Set.domRestrict_apply, branchWeight, Set.indicator_of_mem w.property, Function.comp_apply]
    rw [heq]
    exact (measurable_rootWeight p).comp hc.measurable
  · have heq : ((p.eval '' c.piece k)ᶜ : Set ℂ).domRestrict (c.branchWeight k) =
        fun _ => 0 := by
      funext w
      simp only [Set.domRestrict_apply, branchWeight, Set.indicator_of_notMem w.property]
    rw [heq]
    exact measurable_const

private lemma lintegral_branchWeight (k : ℕ) {U : Set ℂ} (hU : MeasurableSet U) :
    ∫⁻ w in U, c.branchWeight k w ∂volume = volume (c.piece k ∩ p.eval ⁻¹' U) := by
  let A := c.piece k ∩ p.eval ⁻¹' U
  have hA : MeasurableSet A := (c.measurableSet_piece k).inter (p.continuous.measurable hU)
  have hsub : A ⊆ c.piece k := inter_subset_left
  have hf' : ∀ z ∈ A, HasFDerivWithinAt p.eval
      ((ContinuousLinearMap.toSpanSingleton ℂ (p.derivative.eval z)).restrictScalars ℝ) A z :=
    fun z _ => ((p.hasStrictDerivAt z).hasStrictFDerivAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [branchWeight, setLIntegral_indicator (c.measurableSet_image k), ← Set.image_inter_preimage]
  change ∫⁻ w in p.eval '' A, rootWeight p ((c.chart k).symm w) ∂volume = volume A
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA hf' ((c.injOn k).mono hsub),
    ← setLIntegral_one (μ := volume) A]
  apply setLIntegral_congr_fun hA
  intro z hz
  dsimp only
  rw [real_det_mulLeft, abs_of_nonneg (sq_nonneg ‖p.derivative.eval z‖), c.inverse_eval (hsub hz), rootWeight]
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (c.regular (hsub hz))), one_pow, ENNReal.ofReal_one]

private lemma tsum_piece_indicator (z : ℂ) :
    ∑' k, (c.piece k).indicator (rootWeight p) z = rootWeight p z := by
  classical
  by_cases hz : p.derivative.eval z = 0
  · simp [Set.indicator_apply, rootWeight, hz]
  · have hcov : z ∈ ⋃ k, c.piece k := by rw [c.cover]; exact hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hcov
    rw [tsum_eq_single k, Set.indicator_of_mem hk]
    intro j hj
    exact Set.indicator_of_notMem (fun hzj => Set.disjoint_left.mp (c.disjoint hj) hzj hk) _

private lemma mem_fiber (hdeg : 0 < p.natDegree) {z w : ℂ} :
    z ∈ (p - C w).roots.toFinset ↔ p.eval z = w := by
  have hne : p - C w ≠ 0 := by
    intro h
    apply hdeg.ne'
    rw [← natDegree_sub_C (p := p) (a := w), h, natDegree_zero]
  simp only [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_C, sub_eq_zero]

private lemma fiber_sum_piece (hdeg : 0 < p.natDegree) (w : ℂ) (k : ℕ) :
    ∑ z ∈ (p - C w).roots.toFinset, (c.piece k).indicator (rootWeight p) z =
      c.branchWeight k w := by
  classical
  by_cases hw : w ∈ p.eval '' c.piece k
  · rw [branchWeight, Set.indicator_of_mem hw]
    obtain ⟨z, hz, heval⟩ := hw
    change p.eval z = w at heval
    subst w
    rw [c.inverse_eval hz]
    refine (Finset.sum_eq_single_of_mem z ((mem_fiber hdeg).2 rfl) ?_).trans
      (Set.indicator_of_mem hz _)
    intro z' hz' hne
    exact Set.indicator_of_notMem (fun hmem => hne (c.injOn k hmem hz ((mem_fiber hdeg).1 hz'))) _
  · rw [branchWeight, Set.indicator_of_notMem hw]
    exact Finset.sum_eq_zero fun z hz => Set.indicator_of_notMem
      (fun hmem => hw ⟨z, hmem, (mem_fiber hdeg).1 hz⟩) _

private lemma fiber_eq_tsum (hdeg : 0 < p.natDegree) (w : ℂ) :
    inverseJacobianSum p w = ∑' k, c.branchWeight k w := by
  classical
  calc
    inverseJacobianSum p w = ∑ z ∈ (p - C w).roots.toFinset, rootWeight p z := rfl
    _ = ∑ z ∈ (p - C w).roots.toFinset, ∑' k, (c.piece k).indicator (rootWeight p) z :=
      Finset.sum_congr rfl fun z _ => (c.tsum_piece_indicator z).symm
    _ = ∑' k, ∑ z ∈ (p - C w).roots.toFinset, (c.piece k).indicator (rootWeight p) z :=
      (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
    _ = ∑' k, c.branchWeight k w := tsum_congr (c.fiber_sum_piece hdeg w)

end RegularPartition

/-- The sum of reciprocal Jacobians over the distinct roots is Borel measurable. -/
theorem measurable_inverseJacobianSum {p : ℂ[X]} (hdeg : 0 < p.natDegree) :
    Measurable (inverseJacobianSum p) := by
  obtain ⟨c⟩ := exists_regular_partition hdeg
  rw [show inverseJacobianSum p = fun w => ∑' k, c.branchWeight k w from funext (c.fiber_eq_tsum hdeg)]
  exact Measurable.tsum c.measurable_branchWeight

/-- Integrating the reciprocal Jacobian over polynomial fibers gives the area of the preimage. -/
theorem lintegral_inverseJacobianSum {p : ℂ[X]} (hdeg : 0 < p.natDegree)
    {U : Set ℂ} (hU : MeasurableSet U) :
    (∫⁻ w in U, inverseJacobianSum p w ∂volume) = volume (p.eval ⁻¹' U) := by
  obtain ⟨c⟩ := exists_regular_partition hdeg
  rw [show inverseJacobianSum p = fun w => ∑' k, c.branchWeight k w from funext (c.fiber_eq_tsum hdeg)]
  rw [lintegral_tsum (fun k => (c.measurable_branchWeight k).aemeasurable)]
  simp_rw [c.lintegral_branchWeight _ hU]
  have hd : Pairwise (Function.onFun Disjoint (fun k => c.piece k ∩ p.eval ⁻¹' U)) :=
    fun i j h => (c.disjoint h).mono Set.inter_subset_left Set.inter_subset_left
  rw [← measure_iUnion hd (fun k => (c.measurableSet_piece k).inter (p.continuous.measurable hU)),
    ← Set.iUnion_inter, c.cover, Set.inter_comm]
  change volume ((p.eval ⁻¹' U) \ {z : ℂ | p.derivative.eval z = 0}) = _
  exact measure_sdiff_null
    ((Polynomial.finite_setOfPred_isRoot (Polynomial.derivative_ne_zero.mpr hdeg.ne')).measure_zero volume)


end Erdos1043Lemniscate

end

section

/- A short regular lemniscate from Pólya's area estimate and polar integration. -/

open MeasureTheory Polynomial Set
open scoped ENNReal Real

namespace Erdos1043Lemniscate

private lemma neg_polar_shift (r θ : ℝ) :
    -Complex.polarCoord.symm (r, θ - Real.pi) = circleMap 0 r θ := by
  apply Complex.ext <;>
    simp [Complex.polarCoord_symm_apply, circleMap_zero_re, circleMap_zero_im,
      Real.cos_sub_pi, Real.sin_sub_pi] <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma angular_lintegral (f : ℂ → ℝ≥0∞) (r : ℝ) :
    (∫⁻ θ in Ioo (-Real.pi) Real.pi, f (-Complex.polarCoord.symm (r, θ)) ∂volume) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ t in Icc (0 : ℝ) 1, f (circleValue r t) ∂volume := by
  let g (t : ℝ) := 2 * Real.pi * t - Real.pi
  have hpos : 0 < 2 * Real.pi := by positivity
  have hI : g '' Ioo (0 : ℝ) 1 = Ioo (-Real.pi) Real.pi := by
    ext θ
    constructor
    · rintro ⟨t, ht, rfl⟩
      change -Real.pi < 2 * Real.pi * t - Real.pi ∧ 2 * Real.pi * t - Real.pi < Real.pi
      constructor
      · linarith [mul_pos hpos ht.1]
      · linarith [mul_lt_mul_of_pos_left ht.2 hpos]
    · intro hθ
      refine ⟨(θ + Real.pi) / (2 * Real.pi), ⟨(div_pos ?_ hpos), (div_lt_iff₀ hpos).2 ?_⟩, ?_⟩
      · linarith [hθ.1]
      · linarith [hθ.2]
      · dsimp [g]
        field_simp
        ring
  have hf' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt g (2 * Real.pi) (Ioo 0 1) t := by
    intro t _
    simpa [g] using (((hasDerivAt_id t).const_mul (2 * Real.pi)).sub_const Real.pi).hasDerivWithinAt
  have hinj : Set.InjOn g (Ioo (0 : ℝ) 1) := by
    intro x _ y _ h
    exact mul_left_cancel₀ hpos.ne' (sub_left_inj.mp h)
  rw [← hI, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hf' hinj]
  simp only [g, neg_polar_shift, abs_of_pos hpos]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.restrict_congr_set Ioo_ae_eq_Icc]
  rfl

private lemma radial_lintegral_le (f : ℂ → ℝ≥0∞) (hf : Measurable f)
    {a b : ℝ} (ha : 0 < a) :
    (∫⁻ r in Ioo a b, ENNReal.ofReal (2 * Real.pi * r) *
        (∫⁻ t in Icc (0 : ℝ) 1, f (circleValue r t) ∂volume) ∂volume) ≤
      ∫⁻ z in {z : ℂ | ‖z‖ ≤ b}, f z ∂volume := by
  let B := {z : ℂ | ‖z‖ ≤ b}
  have hB : MeasurableSet B := (isClosed_le continuous_norm continuous_const).measurableSet
  let F := B.indicator f
  let G := fun u : ℝ × ℝ => ENNReal.ofReal u.1 * F (-Complex.polarCoord.symm u)
  have hc : Continuous (fun u : ℝ × ℝ => Complex.polarCoord.symm u) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  have hG : Measurable G := measurable_fst.ennreal_ofReal.mul ((hf.indicator hB).comp hc.neg.measurable)
  have hpolar : (∫⁻ z in B, f z ∂volume) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi, G (r, θ) ∂volume ∂volume := by
    calc
      _ = ∫⁻ z, F z ∂volume := (lintegral_indicator hB f).symm
      _ = ∫⁻ z, F (-z) ∂volume := (lintegral_neg_eq_self F).symm
      _ = ∫⁻ u in polarCoord.target, G u ∂volume :=
        (Complex.lintegral_comp_polarCoord_symm (fun z => F (-z))).symm
      _ = _ := setLIntegral_prod G hG.aemeasurable
  change _ ≤ ∫⁻ z in B, f z ∂volume
  rw [hpolar]
  refine le_trans ?_ (lintegral_mono_set (fun r hr => ha.trans hr.1 : Ioo a b ⊆ Ioi 0))
  apply le_of_eq
  refine setLIntegral_congr_fun measurableSet_Ioo (fun r hr => ?_)
  have hr₀ := ha.trans hr.1
  have hg (θ : ℝ) : G (r, θ) = ENNReal.ofReal r * f (-Complex.polarCoord.symm (r, θ)) := by
    have hmem : -Complex.polarCoord.symm (r, θ) ∈ B := by
      change ‖-Complex.polarCoord.symm (r, θ)‖ ≤ b
      simpa only [norm_neg, Complex.norm_polarCoord_symm, abs_of_pos hr₀] using hr.2.le
    exact congrArg (ENNReal.ofReal r * ·) (Set.indicator_of_mem hmem _)
  simp_rw [hg]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, angular_lintegral, ← mul_assoc,
    ← ENNReal.ofReal_mul hr₀.le, mul_comm r]

private lemma lintegral_inv_Ioo {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫⁻ r in Ioo a b, ENNReal.ofReal r⁻¹ ∂volume) = ENNReal.ofReal (Real.log (b / a)) := by
  have hc : ContinuousOn (fun r : ℝ => r⁻¹) (Icc a b) :=
    continuousOn_id.inv₀ (fun x hx => (lt_of_lt_of_le ha hx.1).ne')
  have hn : ∀ᵐ r ∂volume.restrict (Ioc a b), 0 ≤ r⁻¹ :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => (inv_pos.mpr (ha.trans hx.1)).le
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hn,
    ← intervalIntegral.integral_of_le hab.le, integral_inv_of_pos ha (ha.trans hab)]

private lemma ae_regularRadius {p : ℂ[X]} (hd : 0 < p.natDegree) :
    ∀ᵐ r : ℝ ∂volume, RegularRadius p r := by
  let B := (fun z : ℂ => ‖p.eval z‖) '' {z : ℂ | p.derivative.eval z = 0}
  have hzero : volume B = 0 :=
    ((Polynomial.finite_setOfPred_isRoot (Polynomial.derivative_ne_zero.mpr hd.ne')).image
      (fun z : ℂ => ‖p.eval z‖)).measure_zero volume
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with r hr
  intro z hzr hzero
  exact hr ⟨z, hzero, hzr⟩

/-- There is a regular circle inside the logarithmic annulus on which the
fiberwise Cauchy--Schwarz bound is strictly below the squared length budget. -/
theorem exists_short_regularRadius (p : ℂ[X]) (hp : p.Monic) (hd : 0 < p.natDegree)
    {R : ℝ} (hR : 0 < R) :
    ∃ r ∈ Ioo (R ^ p.natDegree) ((Real.sqrt (Real.exp 1) * R) ^ p.natDegree),
      RegularRadius p r ∧ ENNReal.ofReal ((2 * Real.pi * r) ^ 2 * (p.natDegree : ℝ)) *
        (∫⁻ t in Icc (0 : ℝ) 1, inverseJacobianSum p (circleValue r t) ∂volume) <
          ENNReal.ofReal ((10.36 * R) ^ 2) := by
  let A := Real.sqrt (Real.exp 1) * R
  let a := R ^ p.natDegree
  let b := A ^ p.natDegree
  let d : ℝ := p.natDegree
  let C := (10.36 * R) ^ 2
  let k := C / (2 * Real.pi * d)
  let M (r : ℝ) := ∫⁻ t in Icc (0 : ℝ) 1, inverseJacobianSum p (circleValue r t) ∂volume
  have hA : 0 < A := mul_pos (Real.sqrt_pos.mpr (Real.exp_pos _)) hR
  have ha : 0 < a := pow_pos hR _
  have hd' : 0 < d := Nat.cast_pos.mpr hd
  have hπ : 0 < Real.pi := Real.pi_pos
  have hC : 0 ≤ C := sq_nonneg _
  have hk : 0 ≤ k := div_nonneg hC (by positivity)
  have hs : 1 < Real.sqrt (Real.exp 1) := by
    rw [← Real.exp_half]
    exact Real.one_lt_exp_iff.mpr (by norm_num)
  have hab : a < b := pow_lt_pow_left₀ (lt_mul_of_one_lt_left hR hs) hR.le hd.ne'
  have hlog : Real.log (b / a) = d / 2 := by
    change Real.log ((Real.sqrt (Real.exp 1) * R) ^ p.natDegree / R ^ p.natDegree) = _
    rw [← div_pow, mul_div_cancel_right₀ _ hR.ne', Real.log_pow, Real.log_sqrt (Real.exp_pos _).le,
      Real.log_exp]
    dsimp [d]
    ring
  have harea : (∫⁻ r in Ioo a b, ENNReal.ofReal (2 * Real.pi * r) * M r ∂volume) ≤
      ENNReal.ofReal (Real.pi * A ^ 2) := by
    refine (radial_lintegral_le _ (measurable_inverseJacobianSum hd) ha).trans ?_
    rw [lintegral_inverseJacobianSum hd (isClosed_le continuous_norm continuous_const).measurableSet]
    exact Erdos1043Polya.closed_area_bound p hp hd hA
  by_contra h
  have hpoint (r : ℝ) (hr : r ∈ Ioo a b) (hreg : RegularRadius p r) :
      ENNReal.ofReal k * ENNReal.ofReal r⁻¹ ≤ ENNReal.ofReal (2 * Real.pi * r) * M r := by
    have hr' := ha.trans hr.1
    have hbad : ENNReal.ofReal C ≤ ENNReal.ofReal ((2 * Real.pi * r) ^ 2 * d) * M r :=
      le_of_not_gt fun hlt => h ⟨r, hr, hreg, hlt⟩
    let m := (2 * Real.pi * r * d)⁻¹
    have hm : 0 ≤ m := by dsimp [m]; positivity
    calc
      _ = ENNReal.ofReal m * ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul hm]
        congr 1
        dsimp [m, k]
        ring
      _ ≤ ENNReal.ofReal m * (ENNReal.ofReal ((2 * Real.pi * r) ^ 2 * d) * M r) :=
        mul_le_mul_of_nonneg_left hbad bot_le
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hm]
        congr 2
        dsimp [m]
        field_simp
  have hcombined : ENNReal.ofReal k * ENNReal.ofReal (d / 2) ≤ ENNReal.ofReal (Real.pi * A ^ 2) := by
    calc
      _ = ∫⁻ r in Ioo a b, ENNReal.ofReal k * ENNReal.ofReal r⁻¹ ∂volume := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_inv_Ioo ha hab, hlog]
      _ ≤ ∫⁻ r in Ioo a b, ENNReal.ofReal (2 * Real.pi * r) * M r ∂volume := by
        apply setLIntegral_mono_ae' measurableSet_Ioo
        filter_upwards [ae_regularRadius hd] with r hr
        exact fun hI => hpoint r hI hr
      _ ≤ _ := harea
  rw [← ENNReal.ofReal_mul hk] at hcombined
  have hupper := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hπ.le (sq_nonneg A))).mp hcombined
  have hslack : 2 * Real.pi * Real.sqrt (Real.exp 1) * R < 10.36 * R :=
    mul_lt_mul_of_pos_right Erdos1043CoverInput.pommerenke_constant_slack hR
  have hsq := pow_lt_pow_left₀ hslack (by positivity : 0 ≤ 2 * Real.pi * Real.sqrt (Real.exp 1) * R)
    (by decide : 2 ≠ 0)
  have hidentity : k * (d / 2) = C / (4 * Real.pi) := by
    dsimp [k]
    field_simp
    ring
  rw [hidentity] at hupper
  have hfinal := (div_le_iff₀ (by positivity : 0 < 4 * Real.pi)).mp hupper
  dsimp [C, A] at hfinal
  nlinarith only [hsq, hfinal]


end Erdos1043Lemniscate

end

section

/- Global lifts of the positively oriented regular circle of a polynomial. -/


open Finset Polynomial Filter Function
open scoped Classical Topology

namespace Erdos1043Lemniscate

/-- Each distinct point of a polynomial fiber counts once. -/
abbrev CircleFiber (p : ℂ[X]) (w : ℂ) := ↥(p - C w).roots.toFinset

lemma circleFiber_mem_iff {p : ℂ[X]} (hdeg : 0 < p.natDegree) {w z : ℂ} :
    z ∈ (p - C w).roots.toFinset ↔ p.eval z = w := by
  have hne : p - C w ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, natDegree_C] at hdeg
    exact lt_irrefl _ hdeg
  simp [Polynomial.mem_roots hne, Polynomial.IsRoot, sub_eq_zero]

lemma lift_circleValue_zero (r : ℝ) : circleValue r 0 = (r : ℂ) := by
  simp [circleValue, circleMap]

lemma lift_circleValue_periodic (r : ℝ) : Periodic (circleValue r) 1 := by
  intro t
  unfold circleValue
  rw [mul_add, mul_one]
  apply periodic_circleMap

lemma lift_circleValue_norm {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖circleValue r t‖ = r := by simp [circleValue, abs_of_nonneg hr]

lemma lift_circleValue_continuous (r : ℝ) : Continuous (circleValue r) := by
  unfold circleValue
  fun_prop

lemma lift_circleValue_hasDerivAt (r t : ℝ) :
    HasDerivAt (circleValue r) ((2 * Real.pi) • (circleValue r t * Complex.I)) t := by
  unfold circleValue
  simpa using!
    (hasDerivAt_circleMap (0 : ℂ) r (2 * Real.pi * t)).scomp t
      ((hasDerivAt_id' t).const_mul (2 * Real.pi))

lemma lift_circleValue_continuousDeriv (r : ℝ) : Continuous (deriv (circleValue r)) := by
  rw [funext (fun t => (lift_circleValue_hasDerivAt r t).deriv)]
  exact ((lift_circleValue_continuous r).mul continuous_const).const_smul (2 * Real.pi : ℝ)

private lemma existsUnique_lift_at {p : ℂ[X]} {r : ℝ} (hr : 0 ≤ r)
    (hreg : RegularRadius p r) {t : ℝ} {z : ℂ} (hz : p.eval z = circleValue r t) :
    ∃! g : C(ℝ, ℂ), g t = z ∧ ∀ u, p.eval (g u) = circleValue r u := by
  let f : C(ℝ, ℂ) := ⟨circleValue r, lift_circleValue_continuous r⟩
  have him (u : ℝ) :
      f u ∈ (p.eval '' {v : ℂ | p.derivative.eval v = 0})ᶜ := by
    rintro ⟨v, hzero, hv⟩
    exact hreg v ((congrArg norm hv).trans (lift_circleValue_norm hr u)) hzero
  have h := p.isCoveringMapOn_eval.existsUnique_continuousMap_lifts f
    (a₀ := t) (e₀ := z) hz him
  simpa only [funext_iff, Function.comp_apply, f, ContinuousMap.coe_mk] using h

/-- The inverse-function theorem upgrades a continuous branch to a differentiable branch. -/
theorem hasDerivAt_lift_circle {p : ℂ[X]} {r : ℝ} (hr : 0 ≤ r)
    (hreg : RegularRadius p r) (g : C(ℝ, ℂ)) (hg : ∀ t, p.eval (g t) = circleValue r t)
    (t : ℝ) :
    HasDerivAt (g : ℝ → ℂ) (deriv (circleValue r) t / p.derivative.eval (g t)) t := by
  have hder := p.hasStrictDerivAt (g t)
  have hne := hreg (g t) (by rw [hg, lift_circleValue_norm hr])
  let inv := hder.localInverse p.eval _ _ hne
  have hinv : HasDerivAt inv (p.derivative.eval (g t))⁻¹ (circleValue r t) := by
    rw [← hg t]
    exact (hder.to_localInverse hne).hasDerivAt
  have heq : (g : ℝ → ℂ) =ᶠ[𝓝 t] inv ∘ circleValue r := by
    have hleft := g.continuous.continuousAt.tendsto.eventually (hder.eventually_left_inverse hne)
    filter_upwards [hleft] with u hu
    simpa [inv, Function.comp_apply, ← hg] using hu.symm
  have hc := (lift_circleValue_hasDerivAt r t).differentiableAt.hasDerivAt
  simpa only [div_eq_mul_inv, smul_eq_mul] using (hinv.scomp t hc).congr_of_eventuallyEq heq

/-- One turn permutes the branches. At every time their values enumerate the full fiber. -/
structure LiftedCircle (p : ℂ[X]) (r : ℝ) where
  lift : CircleFiber p (r : ℂ) → C(ℝ, ℂ)
  start : ∀ i, lift i 0 = i.val
  eval_lift : ∀ i t, p.eval (lift i t) = circleValue r t
  fiberEquiv : ∀ t, CircleFiber p (r : ℂ) ≃ CircleFiber p (circleValue r t)
  fiberEquiv_apply : ∀ i t, (fiberEquiv t i).val = lift i t
  monodromy : Equiv.Perm (CircleFiber p (r : ℂ))
  shift : ∀ i t, lift i (t + 1) = lift (monodromy i) t
  hasDeriv : ∀ i t, HasDerivAt (lift i : ℝ → ℂ)
    (deriv (circleValue r) t / p.derivative.eval (lift i t)) t
  continuousDeriv : ∀ i, Continuous (deriv (lift i : ℝ → ℂ))

/-- Lifting the circle to the complement of the critical values, at every real time. -/
def polynomialLiftedCircle (p : ℂ[X]) {r : ℝ} (hdeg : 0 < p.natDegree)
    (hr : 0 ≤ r) (hreg : RegularRadius p r) : LiftedCircle p r := by
  have hex (i : CircleFiber p (r : ℂ)) := existsUnique_lift_at hr hreg
    ((circleFiber_mem_iff hdeg).1 i.property |>.trans (lift_circleValue_zero r).symm)
  let g (i : CircleFiber p (r : ℂ)) := (hex i).exists.choose
  have gstart (i) : g i 0 = i.val := (hex i).exists.choose_spec.1
  have geq (i) (u : ℝ) : p.eval (g i u) = circleValue r u := (hex i).exists.choose_spec.2 u
  have gunique (i) (f : C(ℝ, ℂ)) (hf : f 0 = i.val) (he : ∀ u, p.eval (f u) = circleValue r u) :
      f = g i := (hex i).unique ⟨hf, he⟩ ⟨gstart i, geq i⟩
  let e (u : ℝ) (i) : CircleFiber p (circleValue r u) :=
    ⟨g i u, (circleFiber_mem_iff hdeg).2 (geq i u)⟩
  have bij (u : ℝ) : Bijective (e u) := by
    constructor
    · intro i j hij
      have hval : g i u = g j u := congrArg Subtype.val hij
      have same : g i = g j := (existsUnique_lift_at hr hreg (geq i u)).unique
        ⟨rfl, geq i⟩ ⟨hval.symm, geq j⟩
      apply Subtype.ext
      rw [← gstart i, ← gstart j, same]
    · intro z
      obtain ⟨f, ⟨hbase, hf⟩⟩ :=
        (existsUnique_lift_at hr hreg ((circleFiber_mem_iff hdeg).1 z.property)).exists
      let i : CircleFiber p (r : ℂ) :=
        ⟨f 0, (circleFiber_mem_iff hdeg).2 ((hf 0).trans (lift_circleValue_zero r))⟩
      refine ⟨i, Subtype.ext ?_⟩
      show g i u = z.val
      rw [← gunique i f rfl hf, hbase]
  have h1 : circleValue r 1 = (r : ℂ) := by
    simpa only [zero_add] using ((lift_circleValue_periodic r) 0).trans (lift_circleValue_zero r)
  let endpoint (i) : CircleFiber p (r : ℂ) :=
    ⟨g i 1, (circleFiber_mem_iff hdeg).2 ((geq i 1).trans h1)⟩
  have endpoint_inj : Injective endpoint := by
    intro i j h
    have he : g i 1 = g j 1 := congrArg Subtype.val h
    exact (bij 1).1 (Subtype.ext he)
  let perm : Equiv.Perm (CircleFiber p (r : ℂ)) :=
    Equiv.ofBijective endpoint ⟨endpoint_inj, Finite.surjective_of_injective endpoint_inj⟩
  have endp (i) : (perm i).val = g i 1 := rfl
  have shift (i) (t : ℝ) : g i (t + 1) = g (perm i) t := by
    let f : C(ℝ, ℂ) := ⟨fun u => g i (u + 1), (g i).continuous.comp (continuous_id.add continuous_const)⟩
    have eqf := gunique (perm i) f (by simpa [f] using (endp i).symm)
      fun u => (geq i (u + 1)).trans (lift_circleValue_periodic r u)
    exact congrArg (fun h : C(ℝ, ℂ) => h t) eqf
  have hd (i) (t : ℝ) := hasDerivAt_lift_circle hr hreg (g i) (geq i) t
  refine ⟨g, gstart, geq, fun u => Equiv.ofBijective (e u) (bij u),
    fun _ _ => rfl, perm, shift, hd, fun i => ?_⟩
  rw [funext fun t => (hd i t).deriv]
  exact (lift_circleValue_continuousDeriv r).div (p.derivative.continuous.comp (g i).continuous)
    fun t => hreg _ ((congrArg norm (geq i t)).trans (lift_circleValue_norm hr t))


end Erdos1043Lemniscate

end

section

/- Allocate each polynomial branch to one lap of one closed curve. -/


open Finset Function MeasureTheory
open scoped Classical

namespace Erdos1043Lemniscate

/-- A permutation written as disjoint cycles, including its fixed points. -/
structure OrbitBlocks {ι : Type*} (σ : Equiv.Perm ι) where
  count : ℕ
  rep : Fin count → ι
  laps : Fin count → ℕ
  positive : ∀ j, 0 < laps j
  closes : ∀ j, σ^[laps j] (rep j) = rep j
  equiv : (Σ j, Fin (laps j)) ≃ ι
  equiv_apply : ∀ j k, equiv ⟨j, k⟩ = σ^[k.val] (rep j)

/-- One representative per orbit and one index per visit before first return. -/
def permutationOrbitBlocks {ι : Type*} [Finite ι] (σ : Equiv.Perm ι) : OrbitBlocks σ := by
  let s := Equiv.Perm.SameCycle.setoid σ
  let Q := Quotient s
  letI : Fintype Q := Fintype.ofFinite Q
  let q := (Fintype.equivFin Q).symm
  let rep (j : Fin (Fintype.card Q)) : ι := (q j).out
  let laps (j : Fin (Fintype.card Q)) := minimalPeriod (σ : ι → ι) (rep j)
  have positive (j) : 0 < laps j :=
    minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts (rep j))
  have closes (j) : σ^[laps j] (rep j) = rep j := iterate_minimalPeriod
  let f (z : Σ j, Fin (laps j)) : ι := σ^[z.2.val] (rep z.1)
  have class_rep (j) : Quotient.mk s (rep j) = q j := Quotient.out_eq _
  have class_f (j) (k : Fin (laps j)) : Quotient.mk s (f ⟨j,k⟩) = q j := by
    refine Eq.trans (Quotient.sound (s := s) ?_) (class_rep j)
    apply Equiv.Perm.SameCycle.symm
    exact ⟨(k.val : ℤ), by simp [f, Equiv.Perm.coe_pow]⟩
  have bij : Bijective f := by
    constructor
    · rintro ⟨j, k⟩ ⟨j', k'⟩ h
      have hj : j = j' := q.injective <| (class_f j k).symm.trans <|
        (congrArg (Quotient.mk s) h).trans (class_f j' k')
      subst j'
      have hk : k = k' := Fin.ext <|
        (iterate_eq_iterate_iff_of_lt_minimalPeriod k.isLt k'.isLt).1 h
      subst k'
      rfl
    · intro i
      let j := q.symm (Quotient.mk s i)
      have hj : Quotient.mk s (rep j) = Quotient.mk s i :=
        (class_rep j).trans (q.apply_symm_apply _)
      have hcycle : σ.SameCycle (rep j) i := Quotient.exact hj
      obtain ⟨k, hk⟩ := hcycle.exists_nat_pow_eq
      refine ⟨⟨j, ⟨k % laps j, Nat.mod_lt _ (positive j)⟩⟩, ?_⟩
      change σ^[k % minimalPeriod (σ : ι → ι) (rep j)] (rep j) = i
      rw [iterate_mod_minimalPeriod_eq]
      simpa [Equiv.Perm.coe_pow] using hk
  exact ⟨_, rep, laps, positive, closes, Equiv.ofBijective f bij, fun _ _ => rfl⟩

lemma shift_nat {ι β : Type*} (σ : Equiv.Perm ι) (g : ι → ℝ → β)
    (hg : ∀ i t, g i (t + 1) = g (σ i) t) (n : ℕ) (i : ι) (t : ℝ) :
    g i (t + n) = g (σ^[n] i) t := by
  induction n generalizing i with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, ← add_assoc, hg, ih, Function.iterate_succ_apply]

/-- Trace the entire orbit once over the unit interval. -/
def OrbitBlocks.curve {ι β : Type*} {σ : Equiv.Perm ι} (B : OrbitBlocks σ)
    (g : ι → ℝ → β) (j : Fin B.count) (t : ℝ) : β := g (B.rep j) (B.laps j * t)

theorem OrbitBlocks.closed {ι β : Type*} {σ : Equiv.Perm ι} (B : OrbitBlocks σ)
    (g : ι → ℝ → β) (hg : ∀ i t, g i (t + 1) = g (σ i) t) (j : Fin B.count) :
    B.curve g j 1 = B.curve g j 0 := by
  simpa [OrbitBlocks.curve, B.closes] using shift_nat σ g hg (B.laps j) (B.rep j) 0

/-- Integrals over the rescaled cycles sum to the single-turn integral over all fibers.
The scalar factor comes from the natural reparametrization of each cycle. -/
theorem OrbitBlocks.integral_eq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {σ : Equiv.Perm ι} (B : OrbitBlocks σ)
    (v : ι → ℝ → E) (hv : ∀ i, Continuous (v i))
    (hs : ∀ i t, v i (t + 1) = v (σ i) t) :
    (∑ j, ∫ t in (0 : ℝ)..1, (B.laps j : ℝ) • v (B.rep j) (B.laps j * t)) =
      ∫ t in (0 : ℝ)..1, ∑ i, v i t := by
  have one (j : Fin B.count) :
      (∫ t in (0 : ℝ)..1, (B.laps j : ℝ) • v (B.rep j) (B.laps j * t)) =
        ∑ k : Fin (B.laps j), ∫ t in (0 : ℝ)..1, v (σ^[k.val] (B.rep j)) t := by
    rw [intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left,
      mul_zero, mul_one, Fin.sum_univ_eq_sum_range
        (fun k : ℕ => ∫ t in (0 : ℝ)..1, v (σ^[k] (B.rep j)) t) (B.laps j)]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => (k : ℝ)) (n := B.laps j) (f := v (B.rep j)) (μ := volume)
      (fun k _ => (hv _).intervalIntegrable _ _)
    rw [Nat.cast_zero] at hadj
    rw [← hadj]
    apply Finset.sum_congr rfl
    intro k hk
    have eqv : (fun t : ℝ => v (B.rep j) (t + k)) = v (σ^[k] (B.rep j)) :=
      funext (shift_nat σ v hs k (B.rep j))
    rw [← eqv, intervalIntegral.integral_comp_add_right, zero_add, Nat.cast_succ, add_comm]
  calc
    _ = ∑ j, ∑ k : Fin (B.laps j),
        ∫ t in (0 : ℝ)..1, v (σ^[k.val] (B.rep j)) t := Finset.sum_congr rfl fun j _ => one j
    _ = ∑ z : Σ j, Fin (B.laps j), ∫ t in (0 : ℝ)..1, v (B.equiv z) t := by
      rw [Fintype.sum_sigma]
      simp only [B.equiv_apply]
    _ = ∑ i, ∫ t in (0 : ℝ)..1, v i t :=
      B.equiv.sum_comp (fun i => ∫ t in (0 : ℝ)..1, v i t)
    _ = _ := (intervalIntegral.integral_finsetSum
      (fun i (_ : i ∈ (Finset.univ : Finset ι)) => (hv i).intervalIntegrable 0 1)).symm


end Erdos1043Lemniscate

end

section

/- Rescaled closed regular lemniscate curves, with exact contour integral conservation. -/


open Finset Function Filter Polynomial Set MeasureTheory
open scoped Classical ENNReal

namespace Erdos1043Lemniscate

/-- A continuously differentiable curve has variation at most its integrated speed. -/
theorem variation_le_integrated_speed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 1 f) {a b : ℝ} :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (∫ t in a..b, ‖deriv f t‖) := by
  obtain ⟨hD, hc⟩ := contDiff_one_iff_deriv.mp hf
  apply iSup_le
  rintro ⟨n, u, hu, hs⟩
  simp only [edist_dist, dist_eq_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ k ∈ range n, ∫ t in u k..u (k + 1), ‖deriv f t‖ := by
      apply Finset.sum_le_sum
      intro k hk
      exact norm_sub_le_integral_of_norm_deriv_le_of_le (hu (Nat.le_succ k))
        hD.continuous.continuousOn hD.differentiableOn
        (Eventually.of_forall fun _ _ => le_rfl) (hc.norm.intervalIntegrable _ _)
    _ = ∫ t in u 0..u n, ‖deriv f t‖ :=
      intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hc.norm.intervalIntegrable _ _)
    _ ≤ _ := intervalIntegral.integral_mono_interval (hs 0).1 (hu n.zero_le) (hs n).2
      (Eventually.of_forall fun t => norm_nonneg (deriv f t)) (hc.norm.intervalIntegrable _ _)

namespace LiftedCircle

variable {p : ℂ[X]} {r : ℝ} (D : LiftedCircle p r)

theorem lift_contDiff (i : CircleFiber p (r : ℂ)) : ContDiff ℝ 1 (D.lift i : ℝ → ℂ) :=
  contDiff_one_iff_deriv.mpr ⟨fun t => (D.hasDeriv i t).differentiableAt, D.continuousDeriv i⟩

theorem lift_injective (t : ℝ) : Injective (fun i => D.lift i t) := by
  intro i j hij
  apply (D.fiberEquiv t).injective
  exact Subtype.ext ((D.fiberEquiv_apply i t).trans (hij.trans (D.fiberEquiv_apply j t).symm))

theorem range_lift (hdeg : 0 < p.natDegree) (t : ℝ) :
    Set.range (fun i => D.lift i t) = {z | p.eval z = circleValue r t} := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact D.eval_lift i t
  · intro hz
    let w : CircleFiber p (circleValue r t) := ⟨z, (circleFiber_mem_iff hdeg).2 hz⟩
    obtain ⟨i, hi⟩ := (D.fiberEquiv t).surjective w
    exact ⟨i, (D.fiberEquiv_apply i t).symm.trans (congrArg Subtype.val hi)⟩

/-- The cycle decomposition of the monodromy of this particular polynomial circle. -/
def blocks : OrbitBlocks D.monodromy := permutationOrbitBlocks D.monodromy

/-- Each closed curve traverses one whole cycle on the common unit time interval. -/
def loop (j : Fin D.blocks.count) : ℝ → ℂ :=
  D.blocks.curve (fun i => D.lift i) j

theorem loop_closed (j : Fin D.blocks.count) : D.loop j 1 = D.loop j 0 :=
  D.blocks.closed (fun i => D.lift i) D.shift j

theorem loop_contDiff (j : Fin D.blocks.count) : ContDiff ℝ 1 (D.loop j) :=
  (D.lift_contDiff (D.blocks.rep j)).comp (contDiff_const.mul contDiff_id)

theorem loop_deriv (j : Fin D.blocks.count) (t : ℝ) :
    deriv (D.loop j) t = (D.blocks.laps j : ℝ) •
      deriv (D.lift (D.blocks.rep j) : ℝ → ℂ) (D.blocks.laps j * t) :=
  deriv_comp_mul_left _ _ _

theorem loop_norm_eval (hr : 0 ≤ r) (j : Fin D.blocks.count) (t : ℝ) :
    ‖p.eval (D.loop j t)‖ = r :=
  (congrArg norm (D.eval_lift (D.blocks.rep j) _)).trans (lift_circleValue_norm hr _)

lemma deriv_shift (i : CircleFiber p (r : ℂ)) (t : ℝ) :
    deriv (D.lift i : ℝ → ℂ) (t + 1) = deriv (D.lift (D.monodromy i) : ℝ → ℂ) t := by
  rw [← deriv_comp_add_const (D.lift i : ℝ → ℂ) 1 t, funext (D.shift i)]

/-- A sum over the lifted branches equals the literal root-set sum at that time. -/
theorem sum_lift_eq_roots {M : Type*} [AddCommMonoid M] (t : ℝ) (f : ℂ → M) :
    ∑ i, f (D.lift i t) = ∑ z ∈ (p - C (circleValue r t)).roots.toFinset, f z := by
  calc
    _ = ∑ z : CircleFiber p (circleValue r t), f z.val := by
      simpa only [D.fiberEquiv_apply] using
        (D.fiberEquiv t).sum_comp (fun z => f z.val)
    _ = _ := Finset.sum_coe_sort _ f

/-- A contour cost homogeneous in its velocity sums to the single-turn integral over
all branches. Continuity is required only along the actual lifted curves. -/
theorem contour_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℂ → ℂ → E)
    (hcont : ∀ i, Continuous (fun t => F (D.lift i t) (deriv (D.lift i : ℝ → ℂ) t)))
    (hscale : ∀ (c : ℝ), 0 ≤ c → ∀ z v, F z (c • v) = c • F z v) :
    (∑ j, ∫ t in (0 : ℝ)..1, F (D.loop j t) (deriv (D.loop j) t)) =
      ∫ t in (0 : ℝ)..1, ∑ i, F (D.lift i t) (deriv (D.lift i : ℝ → ℂ) t) := by
  let v (i : CircleFiber p (r : ℂ)) (t : ℝ) := F (D.lift i t) (deriv (D.lift i : ℝ → ℂ) t)
  have hs (i) (t : ℝ) : v i (t + 1) = v (D.monodromy i) t := by
    simp only [v, D.shift, D.deriv_shift]
  refine Eq.trans ?_ (D.blocks.integral_eq v hcont hs)
  apply Finset.sum_congr rfl
  intro j hj
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [D.loop_deriv, hscale _ (Nat.cast_nonneg _)]
  rfl

/-- The full sum of polygon-usable variations is at most the integrated
single-turn speed of all the polynomial branches. -/
theorem variation_le :
    (∑ j, eVariationOn (D.loop j) (Icc (0 : ℝ) 1)) ≤
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, ∑ i, ‖deriv (D.lift i : ℝ → ℂ) t‖) := by
  have hspeed := D.contour_integral_eq (fun _ v => ‖v‖) (fun i => (D.continuousDeriv i).norm)
    (fun c hc _ v => by simp only [norm_smul, Real.norm_of_nonneg hc, smul_eq_mul])
  calc
    _ ≤ ∑ j, ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖deriv (D.loop j) t‖) :=
      Finset.sum_le_sum fun j _ => variation_le_integrated_speed (D.loop_contDiff j)
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg, hspeed]
      exact fun j _ => intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => norm_nonneg _)

lemma lift_ne_of_sublevel {x : ℂ} (hx : ‖p.eval x‖ < r) (i) (t : ℝ) : D.lift i t ≠ x := by
  intro h
  have he := (congrArg norm (D.eval_lift i t)).trans (lift_circleValue_norm
    ((norm_nonneg _).trans hx.le) t)
  rw [h] at he
  exact hx.ne he

/-- The sum of the integrals of dz/(z-x) over the closed loops is the
single-turn integral of the trace over the polynomial fiber. -/
theorem log_integral_eq {x : ℂ} (hx : ‖p.eval x‖ < r) :
    (∑ j, ∫ t in (0 : ℝ)..1, deriv (D.loop j) t / (D.loop j t - x)) =
      ∫ t in (0 : ℝ)..1, ∑ i, deriv (D.lift i : ℝ → ℂ) t / (D.lift i t - x) := by
  apply D.contour_integral_eq (fun z v => v / (z - x))
  · intro i
    exact (D.continuousDeriv i).div ((D.lift i).continuous.sub continuous_const)
      (fun t => sub_ne_zero.mpr (D.lift_ne_of_sublevel hx i t))
  · exact fun c _ z v => smul_div_assoc c v (z - x)

end LiftedCircle


end Erdos1043Lemniscate

end

section

/- Convex hull enclosure from a nonzero sum of closed contour integrals. -/

open Set MeasureTheory

namespace Erdos1043Lemniscate

private theorem mul_coeff_of_dual (f : ℂ →L[ℂ] ℂ) (x : ℂ) :
    f x = f 1 * x := by
  calc
    f x = f (x • (1 : ℂ)) := by simp
    _ = x • f 1 := map_smul f _ _
    _ = f 1 * x := mul_comm _ _

private theorem supporting_multiplier {S : Set ℂ} (hS : S.Nonempty) {x : ℂ}
    (hx : x ∉ interior (convexHull ℝ S)) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ y ∈ S, 0 ≤ (a * (y - x)).re := by
  let A := convexHull ℝ S
  have hc : Convex ℝ A := convex_convexHull _ _
  have hsub : S ⊆ A := subset_convexHull _ _
  suffices ∃ f : ℂ →L[ℂ] ℂ, f ≠ 0 ∧ ∀ y ∈ S, (f y).re ≤ (f x).re by
    obtain ⟨f, hf, hle⟩ := this
    refine ⟨-(f 1), ?_, fun y hy => ?_⟩
    · intro hz
      apply hf
      have hzero := neg_eq_zero.mp hz
      apply ContinuousLinearMap.ext
      intro z
      change f z = 0
      rw [mul_coeff_of_dual, hzero, zero_mul]
    · rw [neg_mul, ← mul_coeff_of_dual, map_sub, Complex.neg_re, Complex.sub_re]
      linarith [hle y hy]
  by_cases hinterior : (interior A).Nonempty
  · obtain ⟨f, hf, hf'⟩ := RCLike.geometric_hahn_banach_of_nonempty_interior_point
      (𝕜 := ℂ) hc hx hinterior
    exact ⟨f, hf, fun y hy => hf' y (hsub hy)⟩
  · let V := affineSpan ℝ A
    have hV : V ≠ ⊤ := fun h => hinterior (hc.interior_nonempty_iff_affineSpan_eq_top.mpr h)
    obtain ⟨y₀, hy₀⟩ := hS
    have hyV : y₀ ∈ V := subset_affineSpan ℝ A (hsub hy₀)
    have hD : V.direction < ⊤ := lt_top_iff_ne_top.mpr fun h =>
      hV ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨y₀, hyV⟩).mp h)
    obtain ⟨g, hg, hker⟩ := V.direction.exists_le_ker_of_lt_top hD
    let l : ℂ →L[ℝ] ℝ := ⟨g, g.continuous_of_finiteDimensional⟩
    have hl : l ≠ 0 := by
      intro hz
      apply hg
      exact congrArg ContinuousLinearMap.toLinearMap hz
    let f := StrongDual.extendRCLikeₗ (𝕜 := ℂ) l
    have hf : f ≠ 0 := fun h => hl <|
      (StrongDual.extendRCLikeₗ (𝕜 := ℂ)).injective (by simpa [f] using h)
    have hvalue (y : ℂ) (hy : y ∈ S) : (f y).re = (f y₀).re := by
      have hker' : g (y - y₀) = 0 :=
        hker (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ A (hsub hy)) hyV)
      rw [map_sub, sub_eq_zero] at hker'
      change (StrongDual.extendRCLikeₗ (𝕜 := ℂ) l y).re =
        (StrongDual.extendRCLikeₗ (𝕜 := ℂ) l y₀).re
      change (RCLike.re ((StrongDual.extendRCLike (𝕜 := ℂ) l) y) : ℝ) =
        RCLike.re ((StrongDual.extendRCLike (𝕜 := ℂ) l) y₀)
      rw [StrongDual.re_extendRCLike_apply, StrongDual.re_extendRCLike_apply]
      exact hker'
    by_cases hle : (f y₀).re ≤ (f x).re
    · exact ⟨f, hf, fun y hy => (hvalue y hy).trans_le hle⟩
    · refine ⟨-f, neg_ne_zero.mpr hf, fun y hy => ?_⟩
      simp only [neg_apply, Complex.neg_re, hvalue y hy, neg_le_neg_iff]
      exact le_of_not_ge hle

private theorem slitPlane_of_nonneg_re {w : ℂ} (h : 0 ≤ w.re) (hw : w ≠ 0) :
    w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases lt_or_eq_of_le h with hp | hz
  · exact Or.inl hp
  · refine Or.inr fun hi => hw ?_
    apply Complex.ext <;> simp [← hz, hi]

/-- A closed differentiable trace whose convex hull interior avoids (x) has
zero contour integral of the reciprocal about (x), provided the trace avoids (x). -/
theorem integral_div_eq_zero_outside_hull {γ : ℝ → ℂ} {γ' : ℝ → ℂ}
    (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ') (hclosed : γ 1 = γ 0)
    {x : ℂ} (hx : x ∉ interior (convexHull ℝ (γ '' Icc (0 : ℝ) 1)))
    (havoid : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ x) :
    (∫ t in (0 : ℝ)..1, γ' t / (γ t - x)) = 0 := by
  have hS : (γ '' Icc (0 : ℝ) 1).Nonempty := ⟨γ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  obtain ⟨a, ha, hside⟩ := supporting_multiplier hS hx
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hlocal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u => Complex.log (a * (γ u - x))) (γ' t / (γ t - x)) t := by
    have hnz := sub_ne_zero.mpr (havoid t ht)
    have hslit := slitPlane_of_nonneg_re (hside (γ t) ⟨t, ht, rfl⟩) (mul_ne_zero ha hnz)
    have hmul : HasDerivAt (fun u => a * (γ u - x)) (a * γ' t) t := by
      exact ((hγ t).sub_const x).const_smul a
    have hquot : γ' t / (γ t - x) = (a * γ' t) * (a * (γ t - x))⁻¹ := by
      field_simp
    rw [hquot]
    exact (Complex.hasDerivAt_log hslit).scomp t hmul
  have hdiv : ContinuousOn (fun t => γ' t / (γ t - x)) (Icc (0 : ℝ) 1) :=
    hγ'.continuousOn.div (hcont.continuousOn.sub continuousOn_const)
      (fun t ht => sub_ne_zero.mpr (havoid t ht))
  have hintegrable : IntervalIntegrable (fun t => γ' t / (γ t - x)) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le zero_le_one] using hdiv)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
    hlocal t (by simpa only [uIcc_of_le zero_le_one] using ht)) hintegrable, hclosed, sub_self]

/-- A nonzero total winding integral gives coverage by a member's convex hull interior. -/
theorem mem_union_hull_interiors_of_total_contour {ι : Type*} [Fintype ι]
    {γ γ' : ι → ℝ → ℂ} (hγ : ∀ i t, HasDerivAt (γ i) (γ' i t) t)
    (hγ' : ∀ i, Continuous (γ' i)) (hclosed : ∀ i, γ i 1 = γ i 0) {x : ℂ}
    (havoid : ∀ i t, t ∈ Icc (0 : ℝ) 1 → γ i t ≠ x)
    (hnonzero : (∑ i, ∫ t in (0 : ℝ)..1, γ' i t / (γ i t - x)) ≠ 0) :
    x ∈ ⋃ i, interior (convexHull ℝ (γ i '' Icc (0 : ℝ) 1)) := by
  by_contra hx
  apply hnonzero
  apply Finset.sum_eq_zero
  intro i _
  exact integral_div_eq_zero_outside_hull (hγ i) (hγ' i) (hclosed i)
    (fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩)) (havoid i)

end Erdos1043Lemniscate

end

section

open Polynomial
open scoped Classical

namespace Erdos1043Fiber

/-- The partial fraction formula for the reciprocal of a polynomial at a simple fiber. -/
theorem resolvent_sum {p : ℂ[X]} (hp : p.Monic) (hdegree : 0 < p.natDegree)
    {w x : ℂ} (hx : p.eval x ≠ w)
    (hsimple : ∀ z, p.eval z = w → p.derivative.eval z ≠ 0) :
    (∑ z ∈ (p - C w).roots.toFinset, (p.derivative.eval z * (z - x))⁻¹) =
      (w - p.eval x)⁻¹ := by
  classical
  let q := p - C w
  let s := q.roots.toFinset
  have hp_degree : 0 < p.degree := by
    rw [degree_eq_natDegree hp.ne_zero]
    exact_mod_cast hdegree
  have hmonic : q.Monic := by
    unfold Monic q
    rw [leadingCoeff_sub_of_degree_lt (lt_of_le_of_lt degree_C_le hp_degree)]
    exact hp.leadingCoeff
  have hsplit : q.Splits := IsAlgClosed.splits q
  have hnodup : q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [count_roots]
    by_contra! hmultiple
    obtain ⟨hz, hderiv⟩ := (one_lt_rootMultiplicity_iff_isRoot hmonic.ne_zero).mp hmultiple
    exact hsimple z (by simpa [q, IsRoot.def, sub_eq_zero] using hz)
      (by simpa [q, IsRoot.def] using hderiv)
  have hq_nodal : Lagrange.nodal s id = q := by
    have hval : s.val = q.roots := by
      change q.roots.toFinset.val = q.roots
      rw [Multiset.toFinset_val, hnodup.dedup]
    simpa only [Lagrange.nodal, Finset.prod, hval, id_eq] using
      (hsplit.eq_prod_roots_of_monic hmonic).symm
  have hs : s.Nonempty := by
    apply Finset.card_pos.mp
    change 0 < q.roots.toFinset.card
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots]
    simpa [q] using hdegree
  have hx_nodes : ∀ z ∈ s, x ≠ id z := by
    intro z hz heq
    apply hx
    rw [heq]
    exact (mem_roots_sub_C hp_degree).mp (Multiset.mem_toFinset.mp hz)
  have hinterp : 1 = (p.eval x - w) * ∑ z ∈ s, Lagrange.nodalWeight s id z * (x - z)⁻¹ := by
    simpa only [Lagrange.interpolate_one Function.injective_id.injOn hs, hq_nodal,
      Pi.one_apply, eval_one, mul_one, id_eq, q, eval_sub, eval_C] using
      (Lagrange.eval_interpolate_not_at_node (s := s) (v := id) 1 hx_nodes)
  have hsum : (∑ z ∈ s, Lagrange.nodalWeight s id z * (x - z)⁻¹) = (p.eval x - w)⁻¹ :=
    eq_inv_of_mul_eq_one_right hinterp.symm
  change (∑ z ∈ s, (p.derivative.eval z * (z - x))⁻¹) = (w - p.eval x)⁻¹
  calc
    _ = -(∑ z ∈ s, Lagrange.nodalWeight s id z * (x - z)⁻¹) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hz, hq_nodal]
      simp only [id_eq, q, derivative_sub, derivative_C, sub_zero]
      rw [show z - x = -(x - z) by abel, mul_neg, inv_neg, mul_inv_rev, mul_comm]
    _ = _ := by rw [hsum, ← inv_neg, neg_sub]

end Erdos1043Fiber

end

section

/- Length and enclosure of the closed lifts of a regular circle. -/

open Finset Polynomial Set MeasureTheory
open scoped Classical ENNReal

namespace Erdos1043Lemniscate

private theorem integral_sq_le_on_unit (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, f t ^ 2 := by
  let m := ∫ t in (0 : ℝ)..1, f t
  have hcont : Continuous (fun t => 2 * m * f t - m ^ 2) :=
    (continuous_const.mul hf).sub continuous_const
  calc
    _ = ∫ t in (0 : ℝ)..1, 2 * m * f t - m ^ 2 := by
      have hprod : IntervalIntegrable (fun t => 2 * m * f t) volume 0 1 :=
        (continuous_const.mul hf).intervalIntegrable _ _
      have hc : IntervalIntegrable (fun _ : ℝ => m ^ 2) volume 0 1 :=
        continuous_const.intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hprod hc, intervalIntegral.integral_const_mul]
      simp only [intervalIntegral.integral_const, sub_zero, one_smul]
      change m ^ 2 = 2 * m * m - m ^ 2
      ring
    _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable _ _)
      ((hf.pow 2).intervalIntegrable _ _) (fun t _ => by
        change 2 * m * f t - m ^ 2 ≤ f t ^ 2
        nlinarith [sq_nonneg (f t - m)])

private theorem card_circleFiber_le {p : ℂ[X]} (hd : 0 < p.natDegree) (w : ℂ) :
    Fintype.card (CircleFiber p w) ≤ p.natDegree := by
  have hp : p ≠ 0 := by rintro rfl; simp at hd
  have hdegree : 0 < p.degree := by
    rw [degree_eq_natDegree hp]
    exact_mod_cast hd
  rw [Fintype.card_coe]
  exact (Multiset.toFinset_card_le _).trans (card_roots_sub_C' hdegree)

/-- Cauchy–Schwarz for the speeds of the lifts and the unit time interval. -/
theorem LiftedCircle.integrated_speed_sq_le {p : ℂ[X]} {r : ℝ}
    (D : LiftedCircle p r) (hd : 0 < p.natDegree) (hr : 0 < r) (hreg : RegularRadius p r) :
    ENNReal.ofReal ((∫ t in (0 : ℝ)..1, ∑ i, ‖deriv (D.lift i : ℝ → ℂ) t‖) ^ 2) ≤
      ENNReal.ofReal ((2 * Real.pi * r) ^ 2 * (p.natDegree : ℝ)) *
        (∫⁻ t in Icc (0 : ℝ) 1, inverseJacobianSum p (circleValue r t) ∂volume) := by
  let F (t : ℝ) := ∑ i, ‖deriv (D.lift i : ℝ → ℂ) t‖
  let G (t : ℝ) := ∑ i, (‖p.derivative.eval (D.lift i t)‖⁻¹) ^ 2
  let a := 2 * Real.pi * r
  let B := a ^ 2 * (p.natDegree : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hF : Continuous F := continuous_finsetSum _ fun i _ => (D.continuousDeriv i).norm
  have hG : Continuous G := by
    apply continuous_finsetSum
    intro i _
    apply Continuous.pow
    refine ((p.derivative.continuous.comp (D.lift i).continuous).norm.inv₀ ?_)
    intro t
    apply norm_ne_zero_iff.mpr
    apply hreg
    rw [D.eval_lift, lift_circleValue_norm hr.le]
  have hGpos (t : ℝ) : 0 ≤ G t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm (i : CircleFiber p (r : ℂ)) (t : ℝ) :
      ‖deriv (D.lift i : ℝ → ℂ) t‖ = a * ‖p.derivative.eval (D.lift i t)‖⁻¹ := by
    have hw : ‖circleValue r t * Complex.I‖ = r := by
      rw [norm_mul, lift_circleValue_norm hr.le, Complex.norm_I, mul_one]
    rw [(D.hasDeriv i t).deriv, norm_div, (lift_circleValue_hasDerivAt r t).deriv,
      norm_smul, hw, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), div_eq_mul_inv]
  have hpoint (t : ℝ) : F t ^ 2 ≤ B * G t := by
    calc
      F t ^ 2 ≤ (Fintype.card (CircleFiber p (r : ℂ)) : ℝ) *
          ∑ i, ‖deriv (D.lift i : ℝ → ℂ) t‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ ≤ (p.natDegree : ℝ) * ∑ i, ‖deriv (D.lift i : ℝ → ℂ) t‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_circleFiber_le hd _))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = B * G t := by
        simp_rw [hnorm, mul_pow, ← Finset.mul_sum]
        change (p.natDegree : ℝ) * (a ^ 2 * G t) = B * G t
        dsimp [B]
        ring
  have hSq : (∫ t in (0 : ℝ)..1, F t) ^ 2 ≤ B * ∫ t in (0 : ℝ)..1, G t := by
    rw [← intervalIntegral.integral_const_mul]
    exact (integral_sq_le_on_unit F hF).trans
      (intervalIntegral.integral_mono_on zero_le_one ((hF.pow 2).intervalIntegrable _ _)
        ((continuous_const.mul hG).intervalIntegrable _ _) (fun t _ => hpoint t))
  have hJac (t : ℝ) : ENNReal.ofReal (G t) = inverseJacobianSum p (circleValue r t) := by
    change ENNReal.ofReal (∑ i, (‖p.derivative.eval (D.lift i t)‖⁻¹) ^ 2) = _
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    exact D.sum_lift_eq_roots t (fun z => ENNReal.ofReal ((‖p.derivative.eval z‖⁻¹) ^ 2))
  have hIntegral : ENNReal.ofReal (∫ t in (0 : ℝ)..1, G t) =
      ∫⁻ t in Icc (0 : ℝ) 1, inverseJacobianSum p (circleValue r t) ∂volume := by
    rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ofReal_integral_eq_lintegral_ofReal hG.continuousOn.integrableOn_Icc (ae_of_all _ hGpos)]
    simp_rw [hJac]
  have h := ENNReal.ofReal_le_ofReal hSq
  rw [ENNReal.ofReal_mul hB, hIntegral] at h
  exact h

/-- Linear rescaling of the counterclockwise circle integral to unit time. -/
private theorem unit_circle_reciprocal_integral {r : ℝ} {x : ℂ} (hx : ‖x‖ < r) :
    (∫ t in (0 : ℝ)..1, deriv (circleValue r) t * (circleValue r t - x)⁻¹) =
      2 * (Real.pi : ℂ) * Complex.I := by
  let f (θ : ℝ) := deriv (circleMap (0 : ℂ) r) θ * (circleMap (0 : ℂ) r θ - x)⁻¹
  have hder (t : ℝ) :
      deriv (circleValue r) t = (2 * Real.pi) • deriv (circleMap (0 : ℂ) r) (2 * Real.pi * t) := by
    rw [(lift_circleValue_hasDerivAt r t).deriv, deriv_circleMap]
    rfl
  calc
    _ = (2 * Real.pi) • ∫ t in (0 : ℝ)..1, f (2 * Real.pi * t) := by
      rw [← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      intro t _
      change deriv (circleValue r) t * (circleValue r t - x)⁻¹ = (2 * Real.pi) • f (2 * Real.pi * t)
      rw [hder, smul_mul_assoc]
      rfl
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
      simpa only [mul_zero, mul_one] using
        (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f (2 * Real.pi))
    _ = _ := by
      have hball : x ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hx
      simpa only [circleIntegral, smul_eq_mul, f] using circleIntegral.integral_sub_inv_of_mem_ball hball

/-- The hull interiors of the closed lifts contain the strict sublevel. -/
theorem LiftedCircle.sublevel_subset_loops {p : ℂ[X]} {r : ℝ} (D : LiftedCircle p r)
    (hp : p.Monic) (hd : 0 < p.natDegree) (hr : 0 < r) (hreg : RegularRadius p r) :
    {x | ‖p.eval x‖ < r} ⊆ ⋃ i, interior (convexHull ℝ (D.loop i '' Icc (0 : ℝ) 1)) := by
  intro x hx
  have hx' : ‖p.eval x‖ < r := hx
  have havoid (i) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : D.loop i t ≠ x := by
    intro heq
    have h := D.loop_norm_eval hr.le i t
    rw [heq] at h
    exact hx'.ne h
  apply mem_union_hull_interiors_of_total_contour
    (γ := D.loop) (γ' := fun i => deriv (D.loop i))
    (fun i t => ((D.loop_contDiff i).differentiable (by norm_num) t).hasDerivAt)
    (fun i => (contDiff_one_iff_deriv.mp (D.loop_contDiff i)).2) D.loop_closed havoid
  rw [D.log_integral_eq hx']
  have hsum (t : ℝ) :
      (∑ i, deriv (D.lift i : ℝ → ℂ) t / (D.lift i t - x)) =
        deriv (circleValue r) t * (circleValue r t - p.eval x)⁻¹ := by
    have hxw : p.eval x ≠ circleValue r t := by
      intro h
      exact hx'.ne ((congrArg norm h).trans (lift_circleValue_norm hr.le t))
    have hsimple (z : ℂ) (hz : p.eval z = circleValue r t) : p.derivative.eval z ≠ 0 :=
      hreg z ((congrArg norm hz).trans (lift_circleValue_norm hr.le t))
    calc
      _ = ∑ i, deriv (circleValue r) t *
          (p.derivative.eval (D.lift i t) * (D.lift i t - x))⁻¹ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(D.hasDeriv i t).deriv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
        ring
      _ = _ := by
        rw [← Finset.mul_sum, D.sum_lift_eq_roots t (fun z => (p.derivative.eval z * (z - x))⁻¹),
          Erdos1043Fiber.resolvent_sum hp hd hxw hsimple]
  simp_rw [hsum]
  rw [unit_circle_reciprocal_integral hx']
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

end Erdos1043Lemniscate

end

section

/- Complete polynomial enclosure and its exact native reduction consumer. -/

open Polynomial Set MeasureTheory
open scoped ENNReal

namespace Erdos1043Lemniscate

/-- Regular circles give a degree-independent budget for closed traces enclosing the
degree-normalized polynomial sublevel. -/
theorem polynomial_closed_loop_bound (p : ℂ[X]) (hp : p.Monic) (hd : 0 < p.natDegree)
    {R : ℝ} (hR : 0 < R) :
    ∃ (m : ℕ) (γ : Fin m → ℝ → ℂ), (∀ i, γ i 1 = γ i 0) ∧
      {x | ‖p.eval x‖ < R ^ p.natDegree} ⊆
        (⋃ i, interior (convexHull ℝ (γ i '' Icc (0 : ℝ) 1))) ∧
      (∑ i, eVariationOn (γ i) (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal (10.36 * R) := by
  obtain ⟨r, hr, hreg, henergy⟩ := exists_short_regularRadius p hp hd hR
  have hrpos : 0 < r := (pow_pos hR _).trans hr.1
  let D := polynomialLiftedCircle p hd hrpos.le hreg
  refine ⟨D.blocks.count, D.loop, D.loop_closed, ?_, ?_⟩
  · have hsub : {x | ‖p.eval x‖ < R ^ p.natDegree} ⊆ {x | ‖p.eval x‖ < r} :=
      fun _ hx => lt_trans hx hr.1
    exact hsub.trans (D.sublevel_subset_loops hp hd hrpos hreg)
  · apply D.variation_le.trans
    apply ENNReal.ofReal_le_ofReal
    have hsq := (D.integrated_speed_sq_le hd hrpos hreg).trans_lt henergy
    by_contra! hlength
    apply hsq.not_ge
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (by positivity : 0 ≤ 10.36 * R) hlength.le _)

end Erdos1043Lemniscate

theorem OMA.solution : OMA.R_Erdos1043_erdos_1043_variants_weak_R1.H1 :=
  Erdos1043CoverInput.native_H1_of_closed_loop_bound fun p hp hd =>
    Erdos1043Lemniscate.polynomial_closed_loop_bound p hp hd (by norm_num)

end

end
