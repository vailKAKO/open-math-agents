import Erdos101NativeRepair.NativePeeling
import Erdos101NativeRepair.OrderedCutConsumer
import Erdos101NativeRepair.AcceptedRobustCore
import Erdos101NativeRepair.AcceptedOrderedCut
import OMAReductions.R_Erdos101_erdos_101_R37_H2_R2_H2_R1

/-!
# Erdős 101 through an ordered cut and peeling on its actual vertex set

The common-secant argument uses the constants and geometric sparsity statement in
the merged reduction `Erdos101.erdos_101.R37.H2.R2.H2.R1`. We reuse its proved
rainbow identification, ordered-strip disjointness, and large-parameter case.
The new peeling lemma uses the total vertex budget proved at the cut.
-/

namespace Erdos101NativeRepair

open EuclideanGeometry Finset
open scoped Classical

/-- The registered geometric sparsity premise supplies the common-secant bound
on the configurations that actually occur in the ordered cut. -/
theorem budgeted_bound_of_sparsity
    (sparse : OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.H2) :
    BudgetedSecantBound := by
  intro ρ hρ M
  by_cases hbig : 512 < ρ ^ 5
  · refine ⟨1, fun n hn B hBcard _ _ _ _ => ?_⟩
    dsimp only
    set sec01 := Finset.image₂ (fun p q : ℝ² => line[ℝ, p, q]) (B 0) (B 1)
    set sec23 := Finset.image₂ (fun p q : ℝ² => line[ℝ, p, q]) (B 2) (B 3)
    have hle_nat : (sec01 ∩ sec23).card ≤ n * n := by
      calc
        (sec01 ∩ sec23).card ≤ sec01.card := Finset.card_le_card Finset.inter_subset_left
        _ ≤ (B 0).card * (B 1).card := Finset.card_image₂_le _ _ _
        _ ≤ n * n := Nat.mul_le_mul (hBcard 0) (hBcard 1)
    have hle_real : ((sec01 ∩ sec23).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : ((sec01 ∩ sec23).card : ℝ) ≤ ((n * n : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
      simpa [sq] using this
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    nlinarith
  · obtain ⟨N, hN⟩ := sparse ρ hρ (le_of_not_gt hbig) M
    refine ⟨max 1 N, fun n hn B hBcard hbudget hord hNC hhered => ?_⟩
    dsimp only
    set A := Finset.image₂ (fun p q : ℝ² => line[ℝ, p, q]) (B 0) (B 1) ∩
      Finset.image₂ (fun p q : ℝ² => line[ℝ, p, q]) (B 2) (B 3)
    by_contra hnotlt
    have hmany : (ρ ^ 5 / 512) * (n : ℝ) ^ 2 ≤ (A.card : ℝ) := le_of_not_gt hnotlt
    have hdisjoint := OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.blocks_pairwise_disjoint hord
    have hrain : ∀ L ∈ A, L ∈ linesWithPointsFor 4 ((Finset.univ.biUnion B : Finset ℝ²) : Set ℝ²) ∧
        ∀ i : Fin 4, ((B i).filter (fun p => p ∈ L)).card = 1 := fun L hL =>
      OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.secant_inter_rainbow
        hord hNC (Finset.mem_inter.mp hL).1 (Finset.mem_inter.mp hL).2
    obtain ⟨U, F, hUB, _, hFrain, hFcard, hUcard, hUdeg⟩ :=
      native_peeling (ρ ^ 5 / 512) n B A (by positivity) ((le_max_left _ _).trans hn)
        hbudget hdisjoint hrain hmany
    have hdiv4 : (ρ ^ 5 / 512) / 4 = ρ ^ 5 / 2048 := by ring
    rw [hdiv4] at hUcard hUdeg
    have hUsub : Finset.univ.biUnion U ⊆ Finset.univ.biUnion B := by
      intro p hp
      obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_biUnion.mpr ⟨i, hi, hUB i hpi⟩
    have hsparse := hN n ((le_max_right _ _).trans hn) U F
      (fun i => (Finset.card_le_card (hUB i)).trans (hBcard i)) hUcard
      (fun i j hij p hp q hq => hord i j hij p (hUB i hp) q (hUB j hq))
      (hNC.subset (Finset.coe_subset.mpr hUsub))
      (fun C hC hM => hhered C (hC.trans hUsub) hM) hFrain hUdeg
    apply not_le_of_gt hsparse
    refine le_trans ?_ hFcard
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hρ5 : 0 ≤ ρ ^ 5 := by positivity
    linarith only [hρ5]

/-- The actual robust-core target needs only the remaining geometric sparsity
premise. The ordered-strip cut is already proved on the merged base. -/
theorem r37_H2_of_sparsity
    (sparse : OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.H2) :
    OMA.R_Erdos101_erdos_101_R37.H2 :=
  r37_H2_of_budgeted_bound acceptedOrderedCut (budgeted_bound_of_sparsity sparse)

/-- The original left-to-solve statement follows from the one explicit geometric
sparsity premise, using both merged extraction lemmas. -/
theorem erdos101_of_remaining_sparsity
    (sparse : OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.H2) :
    type_of% @Erdos101.erdos_101 :=
  OMA.R_Erdos101_erdos_101_R37.main acceptedRobustCore (r37_H2_of_sparsity sparse)

end Erdos101NativeRepair

#print axioms Erdos101NativeRepair.budgeted_bound_of_sparsity
#print axioms Erdos101NativeRepair.r37_H2_of_sparsity
#print axioms Erdos101NativeRepair.erdos101_of_remaining_sparsity
