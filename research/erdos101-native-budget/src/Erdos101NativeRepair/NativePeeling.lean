import FormalConjectures.ErdosProblems.«101»

/-!
# Finite peeling with the total vertex budget of the Erdős 101 ordered-strip cut

The earlier cut in `Erdos101.erdos_101.R37.H2.R2` keeps all four blocks inside a
single set `S`, and calls the common-secant bound with `n = S.card`. Its
`union_sub` proof supplies the total budget used below. The conclusion keeps
the degree and part-size thresholds from `Erdos101.erdos_101.R37.H2.R2.H2.R1.H1`
and has a larger retained line count.

The proof maximizes the number of surviving edges minus a linear vertex cost.
The determination of a true affine line by two distinct points follows the
argument in the upstream ordered-strip reduction, via Mathlib.
-/

namespace Erdos101NativeRepair

open EuclideanGeometry Finset
open scoped Classical

/-- A maximum of the induced edge count minus a linear vertex cost gives a
subfamily of high minimum degree and an explicit bound on its loss of edges. -/
theorem exists_induced_min_degree {V I : Type*} (S : Finset V) (A : Finset I)
    (E : I → Finset V) (d : ℝ) (hd : 0 ≤ d)
    (hS : ∀ L ∈ A, E L ⊆ S) :
    ∃ W : Finset V, ∃ F : Finset I,
      W ⊆ S ∧ F ⊆ A ∧
      (∀ L ∈ F, E L ⊆ W) ∧
      (A.card : ℝ) - d * S.card ≤ (F.card : ℝ) ∧
      ∀ p ∈ W, d ≤ ((F.filter (fun L => p ∈ E L)).card : ℝ) := by
  classical
  let retained (W : Finset V) := A.filter (fun L => E L ⊆ W)
  let score (W : Finset V) : ℝ := (retained W).card - d * W.card
  have hSS : S ∈ S.powerset := Finset.mem_powerset.mpr (Subset.rfl)
  obtain ⟨W, hW, hmax⟩ := Finset.exists_max_image S.powerset score ⟨S, hSS⟩
  have hWS := Finset.mem_powerset.mp hW
  let F := retained W
  have hretS : retained S = A := by
    ext L
    exact Finset.mem_filter.trans ⟨And.left, fun hL => ⟨hL, hS L hL⟩⟩
  have hmass := hmax S hSS
  change (retained S).card - d * S.card ≤ (F.card : ℝ) - d * W.card at hmass
  rw [hretS] at hmass
  refine ⟨W, F, hWS, Finset.filter_subset _ _, fun L hL => (Finset.mem_filter.mp hL).2,
    hmass.trans (sub_le_self _ (mul_nonneg hd (Nat.cast_nonneg _))), ?_⟩
  intro p hp
  have hremoved := hmax (W.erase p)
    (Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hWS))
  have hretErase : retained (W.erase p) = F.filter (fun L => p ∉ E L) := by
    ext L
    simp only [F, retained, Finset.mem_filter, Finset.subset_erase, and_assoc]
  change (retained (W.erase p)).card - d * (W.erase p).card ≤ (F.card : ℝ) - d * W.card
    at hremoved
  rw [hretErase] at hremoved
  have hcardW : ((W.erase p).card : ℝ) + 1 = W.card := by
    exact_mod_cast Finset.card_erase_add_one hp
  have hcardF : ((F.filter (fun L => p ∈ E L)).card : ℝ) +
      (F.filter (fun L => p ∉ E L)).card = F.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := F) (fun L => p ∈ E L)
  rw [← hcardW, mul_add, mul_one] at hremoved
  linarith only [hremoved, hcardF]

private lemma determined_by_two {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

/-- Four-strip peeling when the union of the strips has at most `n` points.
The surviving lines retain all four original points. Their cardinality is at
least `3*c*n²/4` and the original `c*n/4` bounds hold in each strip. -/
theorem native_peeling (c : ℝ) (n : ℕ) (B : Fin 4 → Finset ℝ²)
    (A : Finset (AffineSubspace ℝ ℝ²)) (hc : 0 < c) (hn : 1 ≤ n)
    (hbudget : (Finset.univ.biUnion B).card ≤ n)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hrain : ∀ L ∈ A, L ∈ linesWithPointsFor 4 ((Finset.univ.biUnion B : Finset ℝ²) : Set ℝ²) ∧
      ∀ i, ((B i).filter (fun p => p ∈ L)).card = 1)
    (hmany : c * (n : ℝ) ^ 2 ≤ (A.card : ℝ)) :
    ∃ (U : Fin 4 → Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)),
      (∀ i, U i ⊆ B i) ∧ F ⊆ A ∧
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 ((Finset.univ.biUnion U : Finset ℝ²) : Set ℝ²) ∧
        ∀ i, ((U i).filter (fun p => p ∈ L)).card = 1) ∧
      (3 * c / 4) * (n : ℝ) ^ 2 ≤ (F.card : ℝ) ∧
      (∀ i, (c / 4) * (n : ℝ) ≤ ((U i).card : ℝ)) ∧
      ∀ i, ∀ p ∈ U i, (c / 4) * (n : ℝ) ≤ ((F.filter (fun L => p ∈ L)).card : ℝ) := by
  classical
  let S := Finset.univ.biUnion B
  let E (L : AffineSubspace ℝ ℝ²) := S.filter (fun p => p ∈ L)
  have hBS (i : Fin 4) : B i ⊆ S :=
    fun _ hp => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩
  obtain ⟨W, F, hWS, hFA, hFW, hmass, hdeg⟩ :=
    exists_induced_min_degree S A E ((c / 4) * (n : ℝ)) (by positivity)
      (fun _ _ => Finset.filter_subset _ _)
  let U (i : Fin 4) := B i ∩ W
  have hUB (i : Fin 4) : U i ⊆ B i := Finset.inter_subset_left
  have hUW : Finset.univ.biUnion U = W := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_inter.mp hi).2
    · intro hp
      obtain ⟨i, hi, hpB⟩ := Finset.mem_biUnion.mp (hWS hp)
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_inter.mpr ⟨hpB, hp⟩⟩
  have htrace : ∀ L ∈ F, ∀ i, ((U i).filter (fun p => p ∈ L)).card = 1 := by
    intro L hL i
    have heq : (U i).filter (fun p => p ∈ L) = (B i).filter (fun p => p ∈ L) := by
      ext p
      constructor
      · intro hp
        obtain ⟨hpU, hpL⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hUB i hpU, hpL⟩
      · intro hp
        obtain ⟨hpB, hpL⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_inter.mpr ⟨hpB, hFW L hL (Finset.mem_filter.mpr ⟨hBS i hpB, hpL⟩)⟩, hpL⟩
    rw [heq]
    exact (hrain L (hFA hL)).2 i
  have hFrain : ∀ L ∈ F,
      L ∈ linesWithPointsFor 4 ((Finset.univ.biUnion U : Finset ℝ²) : Set ℝ²) ∧
      ∀ i : Fin 4, ((U i).filter (fun p => p ∈ L)).card = 1 := by
    intro L hL
    refine ⟨?_, htrace L hL⟩
    obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hcount⟩ := (hrain L (hFA hL)).1
    rw [hUW]
    have keep {p : ℝ²} (hpS : p ∈ S) (hpL : p ∈ line[ℝ, a, b]) : p ∈ W :=
      hFW _ hL (Finset.mem_filter.mpr ⟨hpS, hpL⟩)
    refine ⟨⟨a, keep ha (left_mem_affineSpan_pair ℝ a b), b,
      keep hb (right_mem_affineSpan_pair ℝ a b), hab, rfl⟩, ?_⟩
    have heq : (line[ℝ, a, b] : Set ℝ²) ∩ (W : Set ℝ²) =
        (line[ℝ, a, b] : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext p
      exact ⟨fun hp => ⟨hp.1, hWS hp.2⟩, fun hp => ⟨hp.1, keep hp.2 hp.1⟩⟩
    rw [heq]
    exact hcount
  have hbudgetR : (S.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hbudget
  have hmassF : (3 * c / 4) * (n : ℝ) ^ 2 ≤ (F.card : ℝ) := by
    have hcost := mul_le_mul_of_nonneg_left hbudgetR (show 0 ≤ (c / 4) * (n : ℝ) by positivity)
    linarith only [hcost, hmany, hmass]
  have hthreshold : (c / 4) * (n : ℝ) ^ 2 ≤ (F.card : ℝ) := by
    refine le_trans ?_ hmassF
    exact mul_le_mul_of_nonneg_right (by linarith only [hc]) (sq_nonneg _)
  refine ⟨U, F, hUB, hFA, hFrain, hmassF, ?_, ?_⟩
  · intro i
    obtain ⟨j, hij⟩ : ∃ j : Fin 4, i ≠ j :=
      if h : i = 0 then ⟨1, h ▸ by decide⟩ else ⟨0, h⟩
    have hcontains : F ⊆ Finset.image₂ (fun p q : ℝ² => line[ℝ, p, q]) (U i) (U j) := by
      intro L hL
      have hit (k : Fin 4) : ∃ p ∈ U k, p ∈ L := by
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [htrace L hL k]; decide)
        exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
      obtain ⟨p, hpi, hpL⟩ := hit i
      obtain ⟨q, hqj, hqL⟩ := hit j
      have hpq : p ≠ q := fun heq =>
        Finset.disjoint_left.mp (hdisj i j hij) (hUB i hpi) (heq ▸ hUB j hqj)
      exact Finset.mem_image₂.mpr ⟨p, hpi, q, hqj,
        determined_by_two ((hrain L (hFA hL)).1) hpL hqL hpq⟩
    have hj : (U j).card ≤ n :=
      (Finset.card_le_card (hUB j)).trans ((Finset.card_le_card (hBS j)).trans hbudget)
    have hcard : F.card ≤ (U i).card * n :=
      (Finset.card_le_card hcontains).trans ((Finset.card_image₂_le ..).trans (Nat.mul_le_mul_left _ hj))
    have hcardR : (F.card : ℝ) ≤ ((U i).card : ℝ) * (n : ℝ) := by exact_mod_cast hcard
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    refine le_of_mul_le_mul_right ?_ hnR
    calc
      (c / 4 * (n : ℝ)) * (n : ℝ) = (c / 4) * (n : ℝ) ^ 2 := by ring
      _ ≤ (F.card : ℝ) := hthreshold
      _ ≤ ((U i).card : ℝ) * (n : ℝ) := hcardR
  · intro i p hp
    obtain ⟨hpB, hpW⟩ := Finset.mem_inter.mp hp
    have hpS := hBS i hpB
    simpa [E, hpS] using hdeg p hpW

end Erdos101NativeRepair

#print axioms Erdos101NativeRepair.exists_induced_min_degree
#print axioms Erdos101NativeRepair.native_peeling
