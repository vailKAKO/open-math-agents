import Mathlib

/-!
# Projective polarity graphs

The use of four-point orthogonality and the comparison of the two plane cardinality
formulas follow the polarity section of the merged He–Ma–Yang proof by @fecheteluca.
https://github.com/lefttosolve2/open-math-agents/blob/e4deeb9337312c4d17a3235c4913c9d5a63c2e1f/proofs/Erdos60.erdos_60.variants.he_ma_yang.lean#L924-L1029
-/

namespace Unit11.Polarity

open Projectivization

abbrev Point (K : Type*) [Field K] := Projectivization K (Fin 3 → K)

/-- The projective polarity graph has an edge between distinct orthogonal points. -/
def P (K : Type*) [Field K] : SimpleGraph (Point K) where
  Adj x y := x ≠ y ∧ x.orthogonal y
  symm := ⟨fun _ _ h => ⟨h.1.symm, orthogonal_comm.mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem P_adj (K : Type*) [Field K] (x y : Point K) :
    (P K).Adj x y ↔ x ≠ y ∧ x.orthogonal y := Iff.rfl

/-- Two distinct projective points cannot have two distinct common orthogonal points. -/
theorem P_free (K : Type*) [Field K] : (SimpleGraph.cycleGraph 4).Free (P K) := by
  rintro ⟨f⟩
  have orthogonal_of_adj {i j : Fin 4} (h : (SimpleGraph.cycleGraph 4).Adj i j) :
      (f i).orthogonal (f j) := ((P_adj K _ _).mp (f.toHom.map_adj h)).2
  rcases Configuration.ofField.eq_or_eq_of_orthogonal
    (orthogonal_of_adj (i := 0) (j := 1) (by decide))
    (orthogonal_of_adj (i := 2) (j := 1) (by decide))
    (orthogonal_of_adj (i := 0) (j := 3) (by decide))
    (orthogonal_of_adj (i := 2) (j := 3) (by decide)) with h | h
  · exact (by decide : (0 : Fin 4) ≠ 2) (f.injective h)
  · exact (by decide : (1 : Fin 4) ≠ 3) (f.injective h)

/-- Distinct nonadjacent points have a common neighbor given by their cross product. -/
theorem exists_common_neighbor (K : Type*) [Field K] {x y : Point K}
    (hxy : x ≠ y) (hnonadj : ¬ (P K).Adj x y) :
    ∃ z, (P K).Adj x z ∧ (P K).Adj z y := by
  classical
  have hnot : ¬ x.orthogonal y := fun h => hnonadj ⟨hxy, h⟩
  let z := x.cross y
  have hx : x.orthogonal z := orthogonal_cross_left hxy
  have hy : z.orthogonal y := cross_orthogonal_right hxy
  exact ⟨z, ⟨fun h => hnot (h.symm ▸ hy), hx⟩, ⟨fun h => hnot (h ▸ hx), hy⟩⟩

/-- An edge has a common neighbor exactly when both endpoints lie off their polar lines. -/
theorem adjacent_common_neighbor_iff (K : Type*) [Field K] {x y : Point K}
    (hxy : (P K).Adj x y) :
    (∃ z, (P K).Adj x z ∧ (P K).Adj z y) ↔ ¬ x.orthogonal x ∧ ¬ y.orthogonal y := by
  constructor
  · rintro ⟨z, hxz, hzy⟩
    have hyx := orthogonal_comm.mp hxy.2
    have hyz := orthogonal_comm.mp hzy.2
    constructor
    · intro hxx
      exact (Configuration.ofField.eq_or_eq_of_orthogonal hxx hyx hxz.2 hyz).elim hxy.1 hxz.1
    · intro hyy
      exact (Configuration.ofField.eq_or_eq_of_orthogonal hxy.2 hyy hxz.2 hyz).elim hxy.1 hzy.1.symm
  · rintro ⟨hxx, hyy⟩
    classical
    let z := x.cross y
    have hx : x.orthogonal z := orthogonal_cross_left hxy.1
    have hy : z.orthogonal y := cross_orthogonal_right hxy.1
    exact ⟨z, ⟨fun h => hxx (h.symm ▸ hx), hx⟩, ⟨fun h => hyy (h ▸ hy), hy⟩⟩

private theorem polar_line_card (K : Type*) [Field K] [Finite K] (x : Point K) :
    ({y | y.orthogonal x} : Set (Point K)).ncard = Nat.card K + 1 := by
  classical
  let : Fintype (Point K) := Fintype.ofFinite _
  let order := Configuration.ProjectivePlane.order (Point K) (Point K)
  have hplane : Nat.card (Point K) = order ^ 2 + order + 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Configuration.ProjectivePlane.card_points (Point K) (Point K)
  have hfield : Nat.card (Point K) = Nat.card K ^ 2 + Nat.card K + 1 := by
    rw [Projectivization.card_of_finrank K (Fin 3 → K) (Module.finrank_fin_fun K)]
    simp [Finset.sum_range_succ]
    omega
  have hmono : StrictMono (fun n : ℕ => n ^ 2 + n + 1) := by
    intro a b hab
    have hp := Nat.pow_le_pow_left hab.le 2
    exact Nat.add_lt_add_right (Nat.add_lt_add_of_le_of_lt hp hab) 1
  have horder : order = Nat.card K := hmono.injective (hplane.symm.trans hfield)
  change Configuration.pointCount (Point K) x = Nat.card K + 1
  exact (Configuration.ProjectivePlane.pointCount_eq (Point K) x).trans (congrArg (· + 1) horder)

private theorem neighborSet_eq_polar_line_sdiff (K : Type*) [Field K] (x : Point K) :
    (P K).neighborSet x = {y : Point K | y.orthogonal x} \ {x} := by
  ext y
  change (x ≠ y ∧ x.orthogonal y) ↔ y.orthogonal x ∧ y ≠ x
  exact ⟨fun h => ⟨orthogonal_comm.mp h.2, h.1.symm⟩,
    fun h => ⟨h.2.symm, orthogonal_comm.mp h.1⟩⟩

/-- The polar line has `Nat.card K + 1` points, at most one of which is removed. -/
theorem neighbor_card_ge (K : Type*) [Field K] [Finite K] (x : Point K) :
    Nat.card K ≤ ((P K).neighborSet x).ncard := by
  have h := Set.pred_ncard_le_ncard_sdiff_singleton {y : Point K | y.orthogonal x} x
  rwa [polar_line_card K x, Nat.add_sub_cancel, ← neighborSet_eq_polar_line_sdiff K x] at h

theorem degree_ge (K : Type*) [Field K] [Finite K] (x : Point K)
    [Fintype ((P K).neighborSet x)] : Nat.card K ≤ (P K).degree x := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact neighbor_card_ge K x

/-- A point on its own polar line attains the degree lower bound. -/
theorem neighbor_card_of_self_orthogonal (K : Type*) [Field K] [Finite K] (x : Point K)
    (hx : x.orthogonal x) : ((P K).neighborSet x).ncard = Nat.card K := by
  rw [neighborSet_eq_polar_line_sdiff K x,
    Set.ncard_sdiff_singleton_of_mem (s := {y : Point K | y.orthogonal x}) hx,
    polar_line_card K x, Nat.add_sub_cancel]

/-- The diagonal removes one point exactly at a self-orthogonal point. -/
theorem degree_add_self_orthogonal (K : Type*) [Field K] [Finite K] (x : Point K)
    [Fintype ((P K).neighborSet x)] [Decidable (x.orthogonal x)] :
    (P K).degree x + (if x.orthogonal x then 1 else 0) = Nat.card K + 1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  by_cases hx : x.orthogonal x
  · rw [if_pos hx, neighbor_card_of_self_orthogonal K x hx]
  · rw [if_neg hx, add_zero, neighborSet_eq_polar_line_sdiff K x,
      Set.sdiff_singleton_eq_self (s := {y : Point K | y.orthogonal x}) hx, polar_line_card K x]

end Unit11.Polarity
