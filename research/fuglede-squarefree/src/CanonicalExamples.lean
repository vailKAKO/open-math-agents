import SquarefreeFuglede
import SquarefreeControls

/-! Apply the checked general proof to concrete families and test its scope at
a repeated prime. -/

namespace FugledeSquarefreeExamples

open Finset FugledePrimePower FugledeSquarefree
open FugledeSquarefreeControls

theorem orderThirty :
    canonicalComplement 30 6 = Thirty.C ∧ ∀ W ∈ Thirty.family, TilesWith W Thirty.C := by
  have hC : canonicalComplement 30 6 = Thirty.C := by
    rw [canonicalComplement, dif_pos (show 6 ∣ 30 by decide)]
    exact Thirty.complement_eq_kernel.symm
  refine ⟨hC, fun W hW => ?_⟩
  obtain ⟨hcard, horth⟩ := Thirty.family_hypotheses.2.2.2 W hW
  rw [← hC]
  exact canonical_tiles Thirty.arithmetic_hypotheses.1 (by decide)
    W Thirty.K hcard Thirty.family_hypotheses.1 horth

theorem orderSix :
    canonicalComplement 6 3 = Six.C ∧ ∀ W ∈ Six.family, TilesWith W Six.C := by
  have hC : canonicalComplement 6 3 = Six.C := by
    rw [canonicalComplement, dif_pos (show 3 ∣ 6 by decide)]
    exact Six.complement_eq_kernel.symm
  refine ⟨hC, fun W hW => ?_⟩
  obtain ⟨hcard, horth⟩ := Six.family_hypotheses.2.2.2 W hW
  rw [← hC]
  exact canonical_tiles Six.arithmetic_hypotheses.1 (by decide)
    W Six.K hcard Six.family_hypotheses.1 horth

private theorem orderTwoCharacter : ZMod.stdAddChar (2 : ZMod 4) = -1 := by
  have h : addOrderOf (2 : ZMod 4) = 2 :=
    (ZMod.addOrderOf_coe 2 (n := 4) (by decide)).trans (by decide)
  exact ((h ▸ primitive_stdAddChar_at (2 : ZMod 4)) :
    IsPrimitiveRoot (ZMod.stdAddChar (2 : ZMod 4)) 2).eq_neg_one_of_two_right

/-- The fixed zero fiber fails for a native two-point spectral pair at
modulus four. -/
theorem orderFour_canonical_fails :
    let W : Finset (ZMod 4) := {0, 2}
    let K : Finset (ZMod 4) := {0, 1}
    W.card = 2 ∧ K.card = 2 ∧ OrthogonalOn K W ∧
      ¬ TilesWith W (canonicalComplement 4 2) := by
  let W : Finset (ZMod 4) := {0, 2}
  let K : Finset (ZMod 4) := {0, 1}
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro a ha b hb hab
    have hab2 : (a - b) * 2 = (2 : ZMod 4) := by
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact (hab rfl).elim | decide
    simp (disch := decide) only [sum_insert, sum_singleton,
      literalPhase_eq_stdAddChar, mul_zero, AddChar.map_zero_eq_one,
      hab2, orderTwoCharacter, add_neg_cancel]
  · have hC : canonicalComplement 4 2 = W := by decide
    rw [hC]
    intro h
    obtain ⟨p, hp, _⟩ := h 1
    have hn : ∀ p : W × W, p.1.1 + p.2.1 ≠ (1 : ZMod 4) := by decide
    exact hn p hp

/-- A witness independent of the spectrum cannot serve all size-two pairs
in order four. The two displayed spectra are allowed to differ. -/
theorem orderFour_no_size_only_complement :
    let W : Finset (ZMod 4) := {0, 2}
    let U : Finset (ZMod 4) := {0, 1}
    W.card = 2 ∧ U.card = 2 ∧ OrthogonalOn U W ∧ OrthogonalOn W U ∧
      ¬ (∃ C : Finset (ZMod 4), TilesWith W C ∧ TilesWith U C) := by
  let W : Finset (ZMod 4) := {0, 2}
  let U : Finset (ZMod 4) := {0, 1}
  refine ⟨by decide, by decide, orderFour_canonical_fails.2.2.1,
    orthogonal_of_complete_residues (m := 2) W U (by decide) (by decide) (by decide), ?_⟩
  have counterexample : ∀ C : Finset (ZMod 4),
      ¬ ((∀ x : ZMod 4, (univ.filter (fun p : W × C => p.1.1 + p.2.1 = x)).card = 1) ∧
        (∀ x : ZMod 4, (univ.filter (fun p : U × C => p.1.1 + p.2.1 = x)).card = 1)) := by
    decide
  rintro ⟨C, hW, hU⟩
  exact counterexample C ⟨fun x => (Fintype.existsUnique_iff_card_one _).mp (hW x),
    fun x => (Fintype.existsUnique_iff_card_one _).mp (hU x)⟩

end FugledeSquarefreeExamples

#print axioms FugledeSquarefreeExamples.orderThirty
#print axioms FugledeSquarefreeExamples.orderSix
#print axioms FugledeSquarefreeExamples.orderFour_canonical_fails

#print axioms FugledeSquarefreeExamples.orderFour_no_size_only_complement
