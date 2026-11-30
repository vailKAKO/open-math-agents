import Exact1070Consumer

/-! Actual graph conventions, small extremal sizes and the strict certificate ratio. -/

namespace GeometryRootReview

open SimpleGraph Filter
open scoped Topology

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem adjacency_along_axis (t : ℝ) :
    (UnitDistancePlaneGraph (Set.univ : Set Plane)).Adj ⟨0, Set.mem_univ _⟩
      ⟨EuclideanSpace.single (0 : Fin 2) t, Set.mem_univ _⟩ ↔ |t| = 1 := by
  change dist (0 : Plane) (EuclideanSpace.single 0 t) = 1 ↔ _
  simp [PiLp.norm_single, Real.norm_eq_abs]

theorem actual_empty_size : _root_.Erdos1070.f 0 = 0 := by
  classical
  let X : Finset Plane := ∅
  have h := _root_.Erdos1070.f_le X
  obtain ⟨S, hS, _, hc⟩ := OMA.E1070H2.iota_attained X
  change _root_.Erdos1070.f 0 ≤ OMA.E1070H2.iota X at h
  have hcard : S.card ≤ 0 := by simpa [X] using Finset.card_le_card hS
  omega

theorem actual_closed_minimum (n : ℕ) :
    ∃ X : Finset Plane, X.card = n ∧ (UnitDistancePlaneGraph (X : Set Plane)).indepNum =
      _root_.Erdos1070.f n := by
  obtain ⟨X, hx, hα⟩ := OMA.E1070H2.attained n
  refine ⟨X, hx, le_antisymm hα ?_⟩
  simpa only [hx] using _root_.Erdos1070.f_le X

theorem actual_singleton_size : _root_.Erdos1070.f 1 = 1 := by
  classical
  obtain ⟨X, hc, hα⟩ := actual_closed_minimum 1
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
  have hsub : ({x} : Finset Plane) ⊆ X := by simpa using hx
  have hlo := OMA.E1070H2.le_iota hsub (by simp)
  have hlo' : 1 ≤ OMA.E1070H2.iota X := by simpa using hlo
  obtain ⟨S, hS, _, hs⟩ := OMA.E1070H2.iota_attained X
  change OMA.E1070H2.iota X = _root_.Erdos1070.f 1 at hα
  have hhi := Finset.card_le_card hS
  omega

theorem positive_ratio_gap :
    (1 / 4 : ℝ) - 1000000018 / 4000716307 = 716235 / 16002865228 := by norm_num

theorem density_one_is_not_universal :
    ¬ ∀ X : Finset ℂ, ∃ B ⊆ X, (X.card : ℝ) ≤ B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, dist x y ≠ 1 := by
  classical
  intro h
  obtain ⟨B, hBX, hc, hfree⟩ := h {0,1}
  have hb : ({0,1} : Finset ℂ).card ≤ B.card := by exact_mod_cast hc
  have he : B = {0,1} := Finset.eq_of_subset_of_card_le hBX hb
  subst B
  exact hfree 0 (by simp) 1 (by simp) (by simp)

end GeometryRootReview

#print axioms GeometryRootReview.adjacency_along_axis
#print axioms GeometryRootReview.actual_empty_size
#print axioms GeometryRootReview.actual_closed_minimum
#print axioms GeometryRootReview.actual_singleton_size
#print axioms GeometryRootReview.positive_ratio_gap
#print axioms GeometryRootReview.density_one_is_not_universal
