import PeelingCounterexample

/-! Positive control for the minimum-degree boundary of the four-partite peeling witness. -/

namespace IndependentPeeling

open Erdos101Peeling EuclideanGeometry Finset
open scoped Classical

/-- For the same input sets, decreasing c until the required degree equals one permits all lines. -/
theorem at_degree_one :
    (1 / 1920 : ℝ) * 7680 ^ 2 ≤ (allLines.card : ℝ) ∧
    ∃ (U : Fin 4 → Finset ℝ²) (A' : Finset (AffineSubspace ℝ ℝ²)),
      (∀ i, U i ⊆ parts i) ∧ A' ⊆ allLines ∧
      (∀ L ∈ A', ∀ i, ((U i).filter (fun p => p ∈ L)).card = 1) ∧
      ((1 / 1920 : ℝ) / 4) * 7680 ^ 2 ≤ (A'.card : ℝ) ∧
      (∀ i, ((1 / 1920 : ℝ) / 4) * 7680 ≤ ((U i).card : ℝ)) ∧
      (∀ i, ∀ p ∈ U i, ((1 / 1920 : ℝ) / 4) * 7680 ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ)) := by
  classical
  let U (i : Fin 4) := (parts i).filter (fun p => ∃ L ∈ allLines, p ∈ L)
  have ht (L) (hL : L ∈ allLines) (i : Fin 4) : ((U i).filter (fun p => p ∈ L)).card = 1 := by
    have he : (U i).filter (fun p => p ∈ L) = (parts i).filter (fun p => p ∈ L) := by
      ext p
      simp only [U, mem_filter]
      exact ⟨fun ⟨⟨hb, _⟩, h⟩ => ⟨hb, h⟩, fun ⟨hb, h⟩ => ⟨⟨hb, L, hL, h⟩, h⟩⟩
    obtain ⟨s, hs⟩ := mem_allLines.mp hL
    rw [he, ← hs]
    exact part_trace s i
  have hpos : 0 < allLines.card := by rw [allLines_card]; decide
  obtain ⟨L, hL⟩ := card_pos.mp hpos
  refine ⟨by rw [allLines_card]; norm_num, U, allLines, fun i => filter_subset _ _, fun _ h => h,
    ht, by rw [allLines_card]; norm_num, ?_, ?_⟩
  · intro i
    have hle : 1 ≤ (U i).card := (ht L hL i) ▸ (card_filter_le (U i) (fun p => p ∈ L))
    norm_num
    exact card_pos.mp hle
  · intro i p hp
    obtain ⟨K, hK, hmem⟩ := (mem_filter.mp hp).2
    have hnon : 0 < (allLines.filter (fun K => p ∈ K)).card :=
      card_pos.mpr ⟨K, mem_filter.mpr ⟨hK, hmem⟩⟩
    norm_num
    exact card_pos.mp hnon

#print axioms at_degree_one

end IndependentPeeling
