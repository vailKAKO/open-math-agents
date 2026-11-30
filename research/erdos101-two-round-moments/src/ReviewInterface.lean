import NativeMomentConsumer
import NativeInterface

/-! Type checks at the two interfaces of the finite extraction step. -/

open EuclideanGeometry Finset
open scoped BigOperators Classical

namespace TwoRoundReview

/-- Read the vertex estimate with the positive naturals and generation predicate of H1. -/
theorem from_native_inputs (T B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (q m : ℕ)
    (hq : 0 < q) (hm : 0 < m) (_nonempty : B.Nonempty)
    (cap : NonCollinearFor 5 (T : Set ℝ²)) (sub : B ⊆ T)
    (gen : ∀ x ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ x ∈ line[ℝ, a, b] ∧ x ∈ line[ℝ, c, d])
    (rich : ∀ L ∈ A, L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²))
    (_avoid : ∀ L ∈ A, ∀ b ∈ B, b ∉ L) :
    letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
    ∃ W : (y : ↥(T \ B)) → Erdos101TwoRound.AnchorWitness B y.val,
      (∀ y, (W y).support.card = 4) ∧
      ∀ x : ↥(T \ B), q^8 ≤ m → 2*m ≤ (Erdos101TwoRound.carrierStar A x.val).card →
        ∃ C : Erdos101TwoRound.carrierStar A x.val → Finset ↥(T \ B),
          (∀ i, (C i).card = 2 ∧ ∀ y ∈ C i, y ≠ x ∧ y.val ∈ i.val) ∧
          (𝔼 χ : B → Fin q,
            if (Erdos101TwoRound.successful (Erdos101TwoRound.prescribedAnchors W C) χ).card ≤ 1
            then (1 : ℝ) else 0) ≤ 2 * (16 * (B.card : ℝ) * (q : ℝ)^4 + 128 * (q : ℝ)^8) / m := by
  let _ : NeZero q := ⟨Nat.ne_of_gt hq⟩
  obtain ⟨W, hW⟩ := Erdos101TwoRound.choose_native_witnesses T B gen
  exact ⟨W, hW, fun x hlarge hdeg =>
    Erdos101TwoRound.native_star_failure T B A x cap sub rich W hm hlarge hdeg⟩

/-- The last field supplied by an assumed extraction uses witnesses in the original A. -/
theorem read_recovery_field
    (ext : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1.H1)
    (T B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (q m : ℕ)
    (hq : 0 < q) (hm : 0 < m) (hne : B.Nonempty)
    (cap : NonCollinearFor 5 (T : Set ℝ²)) (sub : B ⊆ T)
    (gen : ∀ x ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ x ∈ line[ℝ, a, b] ∧ x ∈ line[ℝ, c, d])
    (rich : ∀ L ∈ A, L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²))
    (avoid : ∀ L ∈ A, ∀ b ∈ B, b ∉ L) :
    let onPair (M : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :=
      ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ y ∈ L ∧ z ∈ L
    ∃ M ⊆ T \ B, ∃ A' ⊆ A, ∀ L ∈ A', ∀ x ∈ T, x ∈ L →
      x ∉ M ∧ ∃ J ∈ A, ∃ K ∈ A, J ≠ K ∧ x ∈ J ∧ x ∈ K ∧ onPair M J ∧ onPair M K := by
  obtain ⟨_, _, M, hM, A', hA, _, _, _, _, _, _, hrec⟩ :=
    ext T B A q m hq hm hne cap sub gen rich avoid
  exact ⟨M, hM, A', hA, hrec⟩

end TwoRoundReview
