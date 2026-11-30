import Mathlib

/-!
# The minimum-boundary obstruction for the equality problem

Original question: Archr, MSE 4941096, July 3, 2024, CC BY-SA 4.0.
https://math.stackexchange.com/questions/4941096/is-there-a-digraph-with-these-3-properties
H2 reduction context: @DavidAGRG, mse-4941096.R2.

The boundary-expansion idea is credited to Daniel Felix's April 2, 2026 answer:
https://mathoverflow.net/questions/436620/seymours-second-neighborhood-conjecture-for-infinite-graphs
This file independently formalizes its consequences for exact equality.
The original `second` definition is copied exactly into a research namespace.
There is no import of the original statement theorem or any unproved graph theorem.
-/

namespace DigraphH2Boundary

def second (out : ℤ → Finset ℤ) (v : ℤ) : Finset ℤ :=
  (out v).biUnion out \ out v

def boundary (out : ℤ → Finset ℤ) (T : Finset ℤ) : Finset ℤ :=
  T.biUnion out \ T

def inducedOut (out : ℤ → Finset ℤ) (T : Finset ℤ) (v : ℤ) : Finset ℤ :=
  out v ∩ T

def MinimumBoundary (out : ℤ → Finset ℤ) (T : Finset ℤ) : Prop :=
  T.Nonempty ∧ ∀ U : Finset ℤ, U.Nonempty → (boundary out T).card ≤ (boundary out U).card

/-- Expanding a finite set by the out-neighborhood of one of its vertices has
boundary cost bounded by the external second-minus-first neighborhood excess. -/
theorem boundary_expansion (out : ℤ → Finset ℤ) (T : Finset ℤ) (v : ℤ) (hv : v ∈ T) :
    (boundary out (T ∪ out v)).card + (out v \ T).card ≤
      (boundary out T).card + (second out v \ T).card := by
  classical
  have hsub : boundary out (T ∪ out v) ⊆
      (boundary out T \ out v) ∪ (second out v \ T) := by
    intro x hx
    obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_biUnion.mp hx
    have hnT : x ∉ T := fun h => hn (Finset.mem_union_left _ h)
    have hnv : x ∉ out v := fun h => hn (Finset.mem_union_right _ h)
    rcases Finset.mem_union.mp hy with hy | hy
    · apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨y, hy, hyx⟩, hnT⟩, hnv⟩
    · apply Finset.mem_union_right
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨y, hy, hyx⟩, hnv⟩, hnT⟩
  have hinter : boundary out T ∩ out v = out v \ T := by
    ext x
    simp only [boundary, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨_, hn⟩, hx⟩
      exact ⟨hx, hn⟩
    · rintro ⟨hx, hn⟩
      exact ⟨⟨⟨v, hv, hx⟩, hn⟩, hx⟩
  have hc := Finset.card_sdiff_add_card_inter (boundary out T) (out v)
  rw [hinter] at hc
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

theorem exists_minimumBoundary (out : ℤ → Finset ℤ) :
    ∃ T : Finset ℤ, MinimumBoundary out T := by
  classical
  have hex : ∃ n : ℕ, ∃ T : Finset ℤ, T.Nonempty ∧ (boundary out T).card = n :=
    ⟨_, {0}, by simp, rfl⟩
  obtain ⟨T, hT, hc⟩ := Nat.find_spec hex
  refine ⟨T, hT, fun U hU => ?_⟩
  rw [hc]
  exact Nat.find_min' hex ⟨U, hU, rfl⟩

theorem minimumBoundary_external_growth (out : ℤ → Finset ℤ) (T : Finset ℤ)
    (hT : MinimumBoundary out T) (v : ℤ) (hv : v ∈ T) :
    (out v \ T).card ≤ (second out v \ T).card := by
  have hmin := hT.2 (T ∪ out v) (hT.1.mono Finset.subset_union_left)
  have he := boundary_expansion out T v hv
  omega

theorem induced_second_subset (out : ℤ → Finset ℤ) (T : Finset ℤ) (v : ℤ) :
    second (inducedOut out T) v ⊆ second out v ∩ T := by
  intro x hx
  obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨y, hy, hyx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hy, _⟩ := Finset.mem_inter.mp hy
  obtain ⟨hyx, hxT⟩ := Finset.mem_inter.mp hyx
  refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hxT⟩
  · exact Finset.mem_biUnion.mpr ⟨y, hy, hyx⟩
  · intro hxv
    exact hn (Finset.mem_inter.mpr ⟨hxv, hxT⟩)

/-- A finite set of minimum outgoing boundary induces a Seymour orientation:
all its strict second degrees are at most its first degrees. -/
theorem minimumBoundary_internal_nonpositive (out : ℤ → Finset ℤ) (T : Finset ℤ)
    (hT : MinimumBoundary out T)
    (htight : ∀ v, (out v).card = (second out v).card) (v : ℤ) (hv : v ∈ T) :
    (second (inducedOut out T) v).card ≤ (inducedOut out T v).card := by
  have he := minimumBoundary_external_growth out T hT v hv
  have hc1 := Finset.card_sdiff_add_card_inter (out v) T
  have hc2 := Finset.card_sdiff_add_card_inter (second out v) T
  have hs := Finset.card_le_card (induced_second_subset out T v)
  have ht := htight v
  change (second (inducedOut out T) v).card ≤ (out v ∩ T).card
  omega

/-- At an internally tight vertex, expanding a minimum-boundary set preserves
the minimum boundary, and no internal two-step endpoint was lost by induction. -/
theorem minimumBoundary_tight_expansion (out : ℤ → Finset ℤ) (T : Finset ℤ)
    (hT : MinimumBoundary out T)
    (htight : ∀ v, (out v).card = (second out v).card) (v : ℤ) (hv : v ∈ T)
    (hi : (second (inducedOut out T) v).card = (inducedOut out T v).card) :
    MinimumBoundary out (T ∪ out v) ∧
      second (inducedOut out T) v = second out v ∩ T ∧
      (out v \ T).card = (second out v \ T).card := by
  have he := minimumBoundary_external_growth out T hT v hv
  have hc1 := Finset.card_sdiff_add_card_inter (out v) T
  have hc2 := Finset.card_sdiff_add_card_inter (second out v) T
  have hs := Finset.card_le_card (induced_second_subset out T v)
  have ht := htight v
  change (second (inducedOut out T) v).card = (out v ∩ T).card at hi
  have heq : (out v \ T).card = (second out v \ T).card := by omega
  have hb := boundary_expansion out T v hv
  have hnon : (T ∪ out v).Nonempty := hT.1.mono Finset.subset_union_left
  have hmin := hT.2 (T ∪ out v) hnon
  have hcard : (boundary out (T ∪ out v)).card = (boundary out T).card := by omega
  refine ⟨⟨hnon, fun U hU => hcard ▸ hT.2 U hU⟩, ?_, heq⟩
  apply Finset.eq_of_subset_of_card_le (induced_second_subset out T v)
  omega

theorem minimumBoundary_positive_of_strong (out : ℤ → Finset ℤ)
    (hconn : ∀ v w, Relation.ReflTransGen (fun i j => j ∈ out i) v w)
    (T : Finset ℤ) (hT : T.Nonempty) : 0 < (boundary out T).card := by
  classical
  by_contra hn
  have hb : boundary out T = ∅ := Finset.card_eq_zero.mp (by omega)
  have hclosed : ∀ v ∈ T, ∀ w ∈ out v, w ∈ T := by
    intro v hv w hw
    by_contra hnot
    have : w ∈ boundary out T := Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨v, hv, hw⟩, hnot⟩
    rw [hb] at this
    exact Finset.notMem_empty _ this
  obtain ⟨v, hv⟩ := hT
  have hT : T.Nonempty := ⟨v, hv⟩
  have hp := hconn v (T.max' hT + 1)
  have hreach : ∀ {w : ℤ}, Relation.ReflTransGen (fun i j => j ∈ out i) v w → w ∈ T := by
    intro w h
    induction h with
    | refl => exact hv
    | tail _ hbc ih => exact hclosed _ ih _ hbc
  have := Finset.le_max' T _ (hreach hp)
  omega

#print axioms boundary_expansion
#print axioms exists_minimumBoundary
#print axioms minimumBoundary_internal_nonpositive
#print axioms minimumBoundary_tight_expansion
#print axioms minimumBoundary_positive_of_strong

end DigraphH2Boundary
