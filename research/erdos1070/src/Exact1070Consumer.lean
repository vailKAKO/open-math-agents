import FormalConjectures.ErdosProblems.«1070»
import AcceptedSubadditivity1070
import Transfer1070

/-!
The normalized sequence here is the sequence in the original Erdős 1070(i) declaration.
The subadditivity proof is the accepted proof by @iskan-ai
(blob b982f5255efcb5fe84ad49e29820931285f7f6a3).
The conversion from planar to complex coordinates follows the accepted Erdős 1070(ii)
reduction by @ysanatomic.
-/

namespace Unit08.Erdos1070

open Filter SimpleGraph
open scoped Topology

private theorem subadditiveF : Subadditive (fun n : ℕ ↦ (_root_.Erdos1070.f n : ℝ)) := by
  intro a b
  change (_root_.Erdos1070.f (a + b) : ℝ) ≤
    (_root_.Erdos1070.f a : ℝ) + (_root_.Erdos1070.f b : ℝ)
  exact_mod_cast OMA.solution a b

private theorem bddNormalized :
    BddBelow (Set.range fun n : ℕ ↦ (_root_.Erdos1070.f n : ℝ) / n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Fekete's infimum for the exact extremal sequence. -/
noncomputable def limitValue : ℝ := subadditiveF.lim

theorem tendsto_normalized :
    Tendsto (fun n : ℕ ↦ (_root_.Erdos1070.f n : ℝ) / n) atTop (𝓝 limitValue) :=
  subadditiveF.tendsto_lim bddNormalized

private theorem zero_le_limit : 0 ≤ limitValue :=
  ge_of_tendsto tendsto_normalized <|
    Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem limit_mul_le_f (n : ℕ) : limitValue * (n : ℝ) ≤ _root_.Erdos1070.f n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have h := subadditiveF.lim_le_div bddNormalized hn.ne'
  exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp h

private theorem limit_le_one : limitValue ≤ 1 := by
  classical
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := {0}
  have h := _root_.Erdos1070.f_le X
  have hf : _root_.Erdos1070.f 1 ≤ 1 := by
    refine (show _root_.Erdos1070.f 1 ≤ (UnitDistancePlaneGraph (X : Set _)).indepNum
      by simpa [X] using h).trans ?_
    obtain ⟨I, hI⟩ := (UnitDistancePlaneGraph (X : Set _)).exists_isNIndepSet_indepNum
    rw [← hI.card_eq]
    simpa [X] using Finset.card_le_univ I
  exact (by simpa using limit_mul_le_f 1 : limitValue ≤ (_root_.Erdos1070.f 1 : ℝ)).trans
    (by exact_mod_cast hf)

private theorem complex_independent (X : Finset ℂ) :
    ∃ B ⊆ X, limitValue * (X.card : ℝ) ≤ B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, dist x y ≠ 1 := by
  classical
  let e := Complex.orthonormalBasisOneI.repr
  let Y := X.map e.toEquiv.toEmbedding
  let G := UnitDistancePlaneGraph (Y : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨D, hD⟩ := G.exists_isNIndepSet_indepNum
  let r : (Y : Set (EuclideanSpace ℝ (Fin 2))) ↪ ℂ :=
    ⟨fun v ↦ e.symm v.val, fun v w hvw ↦ Subtype.ext (e.symm.injective hvw)⟩
  refine ⟨D.map r, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp (show y.val ∈ Y from y.property)
    convert hz using 1
    change e.symm y.val = z
    exact e.symm_apply_eq.mpr hzy.symm
  · rw [Finset.card_map, hD.card_eq]
    have hc : Y.card = X.card := Finset.card_map _
    rw [← hc]
    exact (limit_mul_le_f Y.card).trans (by exact_mod_cast _root_.Erdos1070.f_le Y)
  · intro x hx y hy hxy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
    have hdist := e.symm.isometry.dist_eq v.val w.val
    change dist (e.symm v.val) (e.symm w.val) = 1 at hxy
    rw [hdist] at hxy
    have hne : v ≠ w := by
      intro eq
      subst w
      simp at hxy
    exact hD.isIndepSet hv hw hne hxy

/-- The same limit is the infimum over the ratios of actual nonempty point sets. -/
theorem limit_eq_infimum_finsets :
    limitValue = sInf {r : ℝ | ∃ X : Finset (EuclideanSpace ℝ (Fin 2)), X.Nonempty ∧
      ((UnitDistancePlaneGraph (X : Set _)).indepNum : ℝ) / X.card = r} := by
  classical
  let S : Set ℝ := {r | ∃ X : Finset (EuclideanSpace ℝ (Fin 2)), X.Nonempty ∧
    ((UnitDistancePlaneGraph (X : Set _)).indepNum : ℝ) / X.card = r}
  change limitValue = sInf S
  have hne : S.Nonempty := ⟨_, {0}, by simp, rfl⟩
  have hlower : ∀ r ∈ S, limitValue ≤ r := by
    rintro _ ⟨X, hX, rfl⟩
    apply (le_div_iff₀ (Nat.cast_pos.mpr hX.card_pos)).mpr
    exact (limit_mul_le_f X.card).trans (by exact_mod_cast _root_.Erdos1070.f_le X)
  refine le_antisymm (le_csInf hne hlower) ?_
  rw [limitValue, Subadditive.lim]
  apply le_csInf (by simp)
  rintro _ ⟨n, hn : 1 ≤ n, rfl⟩
  obtain ⟨X, hcard, hX⟩ := OMA.E1070H2.attained n
  have hn0 : 0 < X.card := hcard ▸ Nat.zero_lt_of_lt hn
  have hf : (_root_.Erdos1070.f n : ℝ) =
      ((UnitDistancePlaneGraph (X : Set _)).indepNum : ℝ) := by
    congr 1
    exact (by simpa [hcard] using _root_.Erdos1070.f_le X :
      _root_.Erdos1070.f n ≤ (UnitDistancePlaneGraph (X : Set _)).indepNum).antisymm hX
  change sInf S ≤ (_root_.Erdos1070.f n : ℝ) / (n : ℝ)
  rw [hf, ← hcard]
  exact csInf_le ⟨limitValue, hlower⟩ ⟨X, Finset.card_pos.mp hn0, rfl⟩

/-- The published certificate coefficients transfer to the limit of the exact sequence. -/
theorem normalized_limit_of_certificate {d n : ℤ} (cert : NumericalCertificate d n) :
    ∃ L : ℝ, Tendsto (fun k : ℕ ↦ (_root_.Erdos1070.f k : ℝ) / k) atTop (𝓝 L) ∧
      0 ≤ L ∧ L ≤ (d : ℝ) / (n : ℝ) :=
  ⟨limitValue, tendsto_normalized, zero_le_limit,
    density_le_of_certificate cert limit_le_one complex_independent⟩

end Unit08.Erdos1070

#print axioms Unit08.Erdos1070.limitValue
#print axioms Unit08.Erdos1070.tendsto_normalized
#print axioms Unit08.Erdos1070.normalized_limit_of_certificate
#print axioms Unit08.Erdos1070.limit_eq_infimum_finsets
