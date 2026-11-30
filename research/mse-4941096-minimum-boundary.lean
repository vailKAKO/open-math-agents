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

/-- A nonnegative balance of first and strict second incidences makes the
support together with its out-neighborhood closed under arcs. -/
theorem balanced_support_closed (out : ℤ → Finset ℤ) (S : Finset ℤ) (weight : ℤ → ℕ)
    (hpositive : ∀ v ∈ S, 0 < weight v)
    (hbalance : ∀ y : ℤ,
      (∑ v ∈ S, if y ∈ second out v then weight v else 0) =
      ∑ v ∈ S, if y ∈ out v then weight v else 0) :
    ∀ x ∈ S ∪ S.biUnion out, ∀ y ∈ out x, y ∈ S ∪ S.biUnion out := by
  classical
  intro x hx y hxy
  apply Finset.mem_union_right
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_biUnion.mpr ⟨x, hx, hxy⟩
  · obtain ⟨v, hvS, hvx⟩ := Finset.mem_biUnion.mp hx
    by_cases hvy : y ∈ out v
    · exact Finset.mem_biUnion.mpr ⟨v, hvS, hvy⟩
    have hy2 : y ∈ second out v := Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨x, hvx, hxy⟩, hvy⟩
    have hle : weight v ≤ ∑ u ∈ S, if y ∈ second out u then weight u else 0 := by
      have h := Finset.single_le_sum (fun u (_ : u ∈ S) =>
        Nat.zero_le (if y ∈ second out u then weight u else 0)) hvS
      simpa only [if_pos hy2] using h
    have hp := lt_of_lt_of_le (hpositive v hvS) hle
    rw [hbalance y] at hp
    by_contra hn
    have hz : (∑ u ∈ S, if y ∈ out u then weight u else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have hno : y ∉ out u := fun hy => hn (Finset.mem_biUnion.mpr ⟨u, hu, hy⟩)
      simp [hno]
    omega

/-- A balanced positive support of internally tight vertices cannot be sealed
inside a minimum-boundary set in a strongly connected infinite graph. -/
theorem balanced_minimumBoundary_has_exit (out : ℤ → Finset ℤ)
    (hconn : ∀ v w, Relation.ReflTransGen (fun i j => j ∈ out i) v w)
    (htight : ∀ v, (out v).card = (second out v).card)
    (T S : Finset ℤ) (hT : MinimumBoundary out T) (hS : S.Nonempty) (hST : S ⊆ T)
    (weight : ℤ → ℕ) (hpositive : ∀ v ∈ S, 0 < weight v)
    (hbalance : ∀ y : ℤ,
      (∑ v ∈ S, if y ∈ second (inducedOut out T) v then weight v else 0) =
      ∑ v ∈ S, if y ∈ inducedOut out T v then weight v else 0)
    (hsTight : ∀ v ∈ S,
      (second (inducedOut out T) v).card = (inducedOut out T v).card) :
    ∃ v ∈ S, ∃ w ∈ out v, w ∉ T := by
  classical
  by_contra hn
  push Not at hn
  have hsec : ∀ v ∈ S, second out v ⊆ T := by
    intro v hv
    have he := (minimumBoundary_tight_expansion out T hT htight v (hST hv) (hsTight v hv)).2.2
    have hfirstEmpty : out v \ T = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (hn v hv)
    have hsecondEmpty : second out v \ T = ∅ := by
      apply Finset.card_eq_zero.mp
      rw [← he, hfirstEmpty, Finset.card_empty]
    exact Finset.sdiff_eq_empty_iff_subset.mp hsecondEmpty
  let C := S ∪ S.biUnion (inducedOut out T)
  have hC : C.Nonempty := hS.mono Finset.subset_union_left
  have hfull : ∀ x ∈ C, out x ⊆ T := by
    intro x hx y hxy
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hn x hx y hxy
    · obtain ⟨v, hv, hvx⟩ := Finset.mem_biUnion.mp hx
      have hvx' := (Finset.mem_inter.mp hvx).1
      by_cases hvy : y ∈ out v
      · exact hn v hv y hvy
      · exact hsec v hv (Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨x, hvx', hxy⟩, hvy⟩)
  have hclosed : ∀ x ∈ C, ∀ y ∈ out x, y ∈ C := by
    intro x hx y hxy
    exact balanced_support_closed (inducedOut out T) S weight hpositive hbalance x hx y
      (Finset.mem_inter.mpr ⟨hxy, hfull x hx hxy⟩)
  have hempty : boundary out C = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hy, hnC⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_biUnion.mp hy
    exact hnC (hclosed x hx y hxy)
  have hp := minimumBoundary_positive_of_strong out hconn C hC
  rw [hempty, Finset.card_empty] at hp
  omega

#print axioms boundary_expansion
#print axioms exists_minimumBoundary
#print axioms minimumBoundary_internal_nonpositive
#print axioms minimumBoundary_tight_expansion
#print axioms minimumBoundary_positive_of_strong
#print axioms balanced_support_closed
#print axioms balanced_minimumBoundary_has_exit

end DigraphH2Boundary
