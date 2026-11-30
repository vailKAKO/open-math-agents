import OMAReductions.R_Erdos101_erdos_101_R12_H2_R3_H2_R2_H2_R1
import Mathlib.Algebra.Order.Chebyshev

/-! Ordered four-cycle supersaturation by common-neighbor counting and Cauchy–Schwarz. -/

open EuclideanGeometry Finset
open scoped Classical Finset

namespace Erdos101Cycles

private theorem card_filter_product {α β : Type*} (s : Finset α) (t : Finset β)
    (R : α → β → Prop) [DecidableRel R] :
    ((s ×ˢ t).filter (fun p => R p.1 p.2)).card = ∑ x ∈ s, (t.filter (R x)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

private noncomputable def edges {α : Type*} (U : Finset α) (R : α → α → Prop) :
    Finset (α × α) :=
  (U ×ˢ U).filter fun p => R p.1 p.2

private theorem mem_edges {α : Type*} {U : Finset α} {R : α → α → Prop} {p : α × α} :
    p ∈ edges U R ↔ (p.1 ∈ U ∧ p.2 ∈ U) ∧ R p.1 p.2 := by
  simp only [edges, mem_filter, mem_product]

private noncomputable def neighbors {α : Type*} (U : Finset α) (R : α → α → Prop)
    (y : α) : Finset α :=
  U.filter fun x => R x y

private noncomputable def common {α : Type*} (U : Finset α) (R : α → α → Prop)
    (p : α × α) : Finset α :=
  U.filter fun y => R p.1 y ∧ R p.2 y

private noncomputable def rectangles {α : Type*} (U : Finset α) (R : α → α → Prop) :
    Finset ((α × α) × (α × α)) :=
  ((U ×ˢ U) ×ˢ (U ×ˢ U)).filter fun z =>
    (R z.1.1 z.2.1 ∧ R z.1.2 z.2.1) ∧ (R z.1.1 z.2.2 ∧ R z.1.2 z.2.2)

private theorem card_edges {α : Type*} (U : Finset α) (R : α → α → Prop) :
    (edges U R).card = ∑ y ∈ U, (neighbors U R y).card := by
  rw [edges, card_filter_product U U R]
  simp only [neighbors, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private theorem sum_codegrees {α : Type*} (U : Finset α) (R : α → α → Prop) :
    ∑ p ∈ U ×ˢ U, (common U R p).card = ∑ y ∈ U, (neighbors U R y).card^2 := by
  calc
    _ = ∑ p ∈ U ×ˢ U, ∑ y ∈ U, if R p.1 y ∧ R p.2 y then 1 else 0 := by
      simp only [common, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ y ∈ U, ∑ p ∈ U ×ˢ U, if R p.1 y ∧ R p.2 y then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro y _
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones,
        Finset.filter_product (fun x => R x y) (fun x => R x y)]
      simp only [Finset.card_product, neighbors, pow_two]

private theorem card_rectangles {α : Type*} (U : Finset α) (R : α → α → Prop) :
    (rectangles U R).card = ∑ p ∈ U ×ˢ U, (common U R p).card^2 := by
  unfold rectangles
  rw [card_filter_product (U ×ˢ U) (U ×ˢ U)
    (fun p q => (R p.1 q.1 ∧ R p.2 q.1) ∧ (R p.1 q.2 ∧ R p.2 q.2))]
  apply sum_congr rfl
  intro p _
  rw [Finset.filter_product (fun y => R p.1 y ∧ R p.2 y) (fun y => R p.1 y ∧ R p.2 y)]
  simp only [Finset.card_product, common, pow_two]

private noncomputable def distinctRectangles {α : Type*} (U : Finset α) (R : α → α → Prop) :
    Finset ((α × α) × (α × α)) :=
  (rectangles U R).filter fun z => z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2

-- Each repeated coordinate eliminates one free choice out of the four.
private theorem diagonal_loss {α : Type*} (U : Finset α) (R : α → α → Prop) :
    (rectangles U R).card ≤ (distinctRectangles U R).card + 2 * U.card^3 := by
  let left := (U ×ˢ (U ×ˢ U)).image (fun z => ((z.1, z.1), z.2))
  let right := ((U ×ˢ U) ×ˢ U).image (fun z => (z.1, (z.2, z.2)))
  have hsub : rectangles U R ⊆ distinctRectangles U R ∪ left ∪ right := by
    intro z hz
    obtain ⟨hp, hq⟩ := mem_product.mp (mem_filter.mp hz).1
    by_cases hleft : z.1.1 = z.1.2
    · apply mem_union_left
      apply mem_union_right
      exact mem_image.mpr ⟨(z.1.1, z.2), mem_product.mpr ⟨(mem_product.mp hp).1, hq⟩,
        Prod.ext (Prod.ext rfl hleft) rfl⟩
    by_cases hright : z.2.1 = z.2.2
    · apply mem_union_right
      exact mem_image.mpr ⟨(z.1, z.2.1), mem_product.mpr ⟨hp, (mem_product.mp hq).1⟩,
        Prod.ext rfl (Prod.ext rfl hright)⟩
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hz, hleft, hright⟩))
  have hl : left.card ≤ U.card^3 :=
    card_image_le.trans_eq (by simp only [card_product]; ring)
  have hr : right.card ≤ U.card^3 :=
    card_image_le.trans_eq (by simp only [card_product]; ring)
  have hc := card_le_card hsub
  have h₀ := card_union_le (distinctRectangles U R) left
  have h₁ := card_union_le (distinctRectangles U R ∪ left) right
  omega

private theorem dense_rectangles {α : Type*} (U : Finset α) (R : α → α → Prop)
    (δ : ℝ) (hδ : 0 < δ) (hU : 0 < U.card)
    (hE : δ * (U.card : ℝ)^2 ≤ ((edges U R).card : ℝ)) :
    δ^4 * (U.card : ℝ)^4 ≤ ((rectangles U R).card : ℝ) := by
  let n : ℝ := U.card
  let d (y : α) : ℝ := (neighbors U R y).card
  let c (p : α × α) : ℝ := (common U R p).card
  have hn : 0 < n := by
    change (0 : ℝ) < (U.card : ℝ)
    exact_mod_cast hU
  have hdeg : δ * n^2 ≤ ∑ y ∈ U, d y := by
    refine hE.trans_eq ?_
    dsimp [d]
    exact_mod_cast card_edges U R
  have hcommon : ∑ y ∈ U, d y^2 = ∑ p ∈ U ×ˢ U, c p := by
    dsimp [d, c]
    exact_mod_cast (sum_codegrees U R).symm
  have hr : ∑ p ∈ U ×ˢ U, c p^2 = ((rectangles U R).card : ℝ) := by
    dsimp [c]
    exact_mod_cast (card_rectangles U R).symm
  have cs1 : (∑ y ∈ U, d y)^2 ≤ n * ∑ y ∈ U, d y^2 :=
    sq_sum_le_card_mul_sum_sq
  have hc : δ^2 * n^3 ≤ ∑ p ∈ U ×ˢ U, c p := by
    apply le_of_mul_le_mul_left _ hn
    calc
      n * (δ^2 * n^3) = (δ * n^2)^2 := by ring
      _ ≤ (∑ y ∈ U, d y)^2 := pow_le_pow_left₀ (by positivity) hdeg 2
      _ ≤ n * ∑ y ∈ U, d y^2 := cs1
      _ = n * ∑ p ∈ U ×ˢ U, c p := by rw [hcommon]
  have cs2 : (∑ p ∈ U ×ˢ U, c p)^2 ≤ n^2 * ∑ p ∈ U ×ˢ U, c p^2 := by
    simpa only [card_product, Nat.cast_mul, pow_two, n] using
      (sq_sum_le_card_mul_sum_sq (s := U ×ˢ U) (f := c))
  change δ^4 * n^4 ≤ _
  apply le_of_mul_le_mul_left _ (pow_pos hn 2)
  calc
    n^2 * (δ^4 * n^4) = (δ^2 * n^3)^2 := by ring
    _ ≤ (∑ p ∈ U ×ˢ U, c p)^2 := pow_le_pow_left₀ (by positivity) hc 2
    _ ≤ n^2 * ∑ p ∈ U ×ˢ U, c p^2 := cs2
    _ = _ := by rw [hr]

private theorem rectangle_edges {α : Type*} {U : Finset α} {R : α → α → Prop}
    {w : (α × α) × (α × α)} (h : w ∈ distinctRectangles U R) :
    (w.1.1 ≠ w.1.2 ∧ w.2.1 ≠ w.2.2) ∧
      (R w.1.1 w.2.1 ∧ R w.1.2 w.2.1) ∧ (R w.1.1 w.2.2 ∧ R w.1.2 w.2.2) := by
  have h' := mem_filter.mp h
  exact ⟨h'.2, (mem_filter.mp h'.1).2⟩

private theorem endpoint_card
    (U : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²))
    (hQ : ∀ q ∈ Q, q.1 ∈ U ∧ q.2.2.2 ∈ U)
    (hinj : ∀ q ∈ Q, ∀ r ∈ Q, q.1 = r.1 → q.2.2.2 = r.2.2.2 → q = r) :
    (edges U (fun x y => ∃ q ∈ Q, q.1 = x ∧ q.2.2.2 = y)).card = Q.card := by
  let endpoint (q : ℝ² × ℝ² × ℝ² × ℝ²) := (q.1, q.2.2.2)
  have he : edges U (fun x y => ∃ q ∈ Q, q.1 = x ∧ q.2.2.2 = y) = Q.image endpoint := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, h₁, h₂⟩ := (mem_edges.mp hp).2
      exact mem_image.mpr ⟨q, hq, Prod.ext h₁ h₂⟩
    · intro hp
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      exact mem_edges.mpr ⟨hQ q hq, q, hq, rfl, rfl⟩
  rw [he]
  apply card_image_of_injOn
  intro q hq r hr eq
  have h₁ : (endpoint q).1 = (endpoint r).1 := congrArg Prod.fst eq
  have h₂ : (endpoint q).2 = (endpoint r).2 := congrArg Prod.snd eq
  exact hinj q hq r hr h₁ h₂

end Erdos101Cycles

open Erdos101Cycles in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R2_H2_R1.H1 := by
  classical
  intro δ hδ
  obtain ⟨M, hM⟩ := exists_nat_gt ((4 : ℝ) / δ^4)
  refine ⟨δ^4 / 2, by positivity, M, ?_⟩
  intro U Q hUM hQ hinj hlarge
  let R (x y : ℝ²) := ∃ q ∈ Q, q.1 = x ∧ q.2.2.2 = y
  let n : ℝ := U.card
  have hUMR : (M : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hUM
  have hmle : (4 : ℝ) / δ^4 < n := hM.trans_le hUMR
  have hn : 0 < (U.card : ℝ) := (by positivity : (0 : ℝ) < 4 / δ^4).trans hmle
  have hU : 0 < U.card := by exact_mod_cast hn
  have hedges : δ * (U.card : ℝ)^2 ≤ ((edges U R).card : ℝ) := by
    rw [endpoint_card U Q hQ hinj]
    exact hlarge
  have hfull := dense_rectangles U R δ hδ hU hedges
  have hcut : (4 : ℝ) ≤ n * δ^4 := (div_le_iff₀ (pow_pos hδ 4)).mp hmle.le
  have h2n : 2*n^3 ≤ (δ^4/2)*n^4 := calc
    _ = 4*(n^3/2) := by ring
    _ ≤ (n*δ^4)*(n^3/2) := mul_le_mul_of_nonneg_right hcut (by positivity)
    _ = _ := by ring
  let C := distinctRectangles U R
  have hloss : ((rectangles U R).card : ℝ) ≤ (C.card : ℝ) + 2*n^3 := by
    dsimp [C, n]
    exact_mod_cast diagonal_loss U R
  have hC : (δ^4/2)*n^4 ≤ (C.card : ℝ) := by
    change δ^4*n^4 ≤ _ at hfull
    calc
      _ = δ^4*n^4 - (δ^4/2)*n^4 := by ring
      _ ≤ ((rectangles U R).card : ℝ) - (δ^4/2)*n^4 := sub_le_sub_right hfull _
      _ ≤ _ := by linarith only [hloss, h2n]
  let flatten := (Equiv.prodAssoc ℝ² ℝ² (ℝ² × ℝ²)).toEmbedding
  refine ⟨C.map flatten, ?_, ?_⟩
  · simpa only [card_map, n] using hC
  intro z hz
  obtain ⟨w, hw, rfl⟩ := mem_map.mp hz
  obtain ⟨hdistinct, hedge⟩ := rectangle_edges hw
  refine ⟨hdistinct.1, hdistinct.2, ?_⟩
  intro x hx y hy
  change x ∈ ([w.1.1, w.1.2] : List ℝ²) at hx
  change y ∈ ([w.2.1, w.2.2] : List ℝ²) at hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact hedge.1.1
  · exact hedge.2.1
  · exact hedge.1.2
  · exact hedge.2.2
