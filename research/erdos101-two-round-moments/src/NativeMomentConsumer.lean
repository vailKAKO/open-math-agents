import AnchorOverlap
import TwoRoundMoments

/-! Use the overlap estimates for the actual four-point carrier stars of Erdős 101. -/

open EuclideanGeometry Finset
open scoped BigOperators Classical

namespace Erdos101TwoRound

/-- Native generation chooses one four-anchor set per non-anchor before any sample is drawn. -/
theorem choose_native_witnesses (T B : Finset ℝ²)
    (gen : ∀ x ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ x ∈ line[ℝ, a, b] ∧ x ∈ line[ℝ, c, d]) :
    ∃ W : (x : ↥(T \ B)) → AnchorWitness B x.val, ∀ x, (W x).support.card = 4 := by
  classical
  have h (x : ↥(T \ B)) : Nonempty (AnchorWitness B x.val) := by
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, h1, h2⟩ := gen x.val x.property
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩,
      fun he => hab (congrArg Subtype.val he), fun he => hcd (congrArg Subtype.val he),
      hne, h1, h2⟩⟩
  refine ⟨fun x => Classical.choice (h x), fun x => ?_⟩
  exact AnchorWitness.support_card _ (Finset.mem_sdiff.mp x.property).2

/-- The arithmetic failure bound applied to the geometry of a native four-point star. -/
theorem native_star_failure (T B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (x : ↥(T \ B)) {q m : ℕ} [NeZero q]
    (cap : NonCollinearFor 5 (T : Set ℝ²)) (sub : B ⊆ T)
    (rich : ∀ L ∈ A, L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²))
    (W : (y : ↥(T \ B)) → AnchorWitness B y.val)
    (hm : 0 < m) (hlarge : q^8 ≤ m) (hdegree : 2*m ≤ (carrierStar A x.val).card) :
    ∃ C : carrierStar A x.val → Finset ↥(T \ B),
      (∀ i, (C i).card = 2 ∧ ∀ y ∈ C i, y ≠ x ∧ y.val ∈ i.val) ∧
      (𝔼 χ : B → Fin q, if (successful (prescribedAnchors W C) χ).card ≤ 1 then (1 : ℝ) else 0) ≤
        2 * (16 * (B.card : ℝ) * (q : ℝ)^4 + 128 * (q : ℝ)^8) / (m : ℝ) := by
  classical
  obtain ⟨C, hC, hdisj⟩ := choose_star_contacts (T \ B) A x rich
  refine ⟨C, hC, ?_⟩
  have hsize (i : carrierStar A x.val) :
      (prescribedAnchors W C i).card ≤ 8 :=
    prescribedAnchors_card_le W C (fun j => (hC j).1) i
  have low (i : carrierStar A x.val) :=
    overlapping_carriers_card_le cap sub W C hdisj (hsize i)
  have high (i : carrierStar A x.val) :=
    heavily_overlapping_carriers_card_le cap sub W C (fun j => (hC j).1) hdisj (hsize i)
  have hd : 2*m ≤ Fintype.card (carrierStar A x.val) := by
    simpa only [Fintype.card_coe] using hdegree
  have hb := mean_failure_le (q := q) (m := m) (prescribedAnchors W C)
    (16*B.card) 128 hsize low high hm hlarge hd
  have hcast : ((16 * B.card : ℕ) : ℝ) = 16 * (B.card : ℝ) := by norm_cast
  rw [hcast] at hb
  exact hb

end Erdos101TwoRound

#print axioms Erdos101TwoRound.mean_weight
#print axioms Erdos101TwoRound.mean_weight_mul
#print axioms Erdos101TwoRound.mean_square_deviation
#print axioms Erdos101TwoRound.mean_failure_le
#print axioms Erdos101TwoRound.AnchorWitness.support_card
#print axioms Erdos101TwoRound.prescribedAnchors_card_le
#print axioms Erdos101TwoRound.overlapping_carriers_card_le
#print axioms Erdos101TwoRound.heavily_overlapping_carriers_card_le
#print axioms Erdos101TwoRound.choose_star_contacts
#print axioms Erdos101TwoRound.choose_native_witnesses
#print axioms Erdos101TwoRound.native_star_failure
