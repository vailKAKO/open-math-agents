import Max160Ranks
import BoundaryControls
import PositiveControl

/-! Literal registered consumers and an input violating only its second tail rank. -/

open Finset OMA.Max160Ranks
namespace RankReview

theorem literal (remaining : RankedRemainder) :
    ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → (∃ y ∈ A.erase 160, 156 ≤ y) → A.card = 9 →
      87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
      ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  native_of_ranked_remainder remaining

open OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1 in
theorem parent (h1 : H1) (h2 : H2) (h3 : H3) (remaining : RankedRemainder) :
    OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1.H4 :=
  main h1 h2 h3 (native_of_ranked_remainder remaining)

def lowSecond : Finset ℕ := {11,13,40,70,90,125,145,156,160}

theorem lowSecond_native : Max160Controls.numericInput lowSecond ∧ 156 ∈ lowSecond.erase 160 := by
  unfold Max160Controls.numericInput lowSecond
  decide +kernel

theorem lowSecond_collision : Collision lowSecond := by
  obtain ⟨⟨ha, hm, hc, _⟩, hb⟩ := lowSecond_native
  apply collision_of_rank_failure ha hm ⟨156, hb, le_rfl⟩ hc
  intro b hb' hmax
  have hk : ∀ u ∈ lowSecond.erase 160, u ≤ 156 := by decide
  obtain rfl : b = 156 := le_antisymm (hk b hb') (hmax 156 hb)
  let B : Finset ℕ := {11,13}
  have hB : B.Nonempty := by decide
  intro valid
  have bad : ¬ tailFloor 156 ({11,13} : Finset ℕ).card ≤ ({11,13} : Finset ℕ).max' (by decide) := by
    decide
  exact bad (valid B (by decide) hB)

end RankReview
