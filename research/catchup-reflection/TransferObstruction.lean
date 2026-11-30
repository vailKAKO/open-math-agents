/-
Copyright 2026 Kako no Nikomi. Apache License, Version 2.0.
Exact finite obstruction to a proposed same-support reentry transfer.
The evaluator and its proved executable bridge are reused with credit from the
Catch-Up Research Authors / Bo Cowgill campaign, revision
b0853b4e71d240ed539855cbaf91da7855a4685f. Original game: Isaksen et al. (2015).
This sparse support is not a counterexample to the interval conjecture.
-/
import CatchUp.Executable

open Finset
namespace CatchUpResearch.TransferObstruction
open CatchUp

def support : Finset ℕ := {4,16,20,24,36,55,69}

theorem parent_loss :
    (⟨support.erase 24,24-4⟩ : Position).value=.loss := by
  rw [←Position.eval_eq_value]
  decide +kernel

theorem genuine_shadow_loss :
    (⟨support \ {24,24-4,36},36⟩ : Position).value=.loss := by
  rw [←Position.eval_eq_value]
  decide +kernel

theorem lifted_position_win :
    (⟨support.erase 36,36-4⟩ : Position).value=.win := by
  rw [←Position.eval_eq_value]
  decide +kernel

/-- Both losing hypotheses are genuine, the shadow can catch up, and the support
has even total and the same anchor/minimum geometry. -/
theorem arithmetic_premises :
    (∀ x∈support, x=4 ∨ 9≤x) ∧ Even (support.sum id) ∧
    ({4,24-8,24-4,24,36} : Finset ℕ) ⊆ support ∧
    36≤(support \ {24,24-4,36}).sum id := by
  decide +kernel

/-- Restoring the balanced triple {4,q-4,q} need not preserve loss, even under
the genuine parent and nonterminal shadow losses. Additional geometric or
strategic information is needed for this particular closure. -/
theorem not_uniform_reentry_transfer :
    ¬ (∀ S : Finset ℕ, ∀ q w : ℕ,
      (∀ x∈S, x=4 ∨ 9≤x) → Even (S.sum id) →
      ({4,q-8,q-4,q,w} : Finset ℕ) ⊆ S →
      23≤q → q<w → w≤(S \ {q,q-4,w}).sum id →
      (⟨S.erase q,q-4⟩ : Position).value=.loss →
      (⟨S \ {q,q-4,w},w⟩ : Position).value=.loss →
      (⟨S.erase w,w-4⟩ : Position).value=.loss) := by
  intro h
  obtain ⟨hshape,heven,hsub,hcatch⟩ := arithmetic_premises
  have hl := h support 24 36 hshape heven hsub (by omega) (by omega) hcatch
    parent_loss genuine_shadow_loss
  rw [lifted_position_win] at hl
  cases hl

#print axioms parent_loss
#print axioms genuine_shadow_loss
#print axioms lifted_position_win
#print axioms arithmetic_premises
#print axioms not_uniform_reentry_transfer
end CatchUpResearch.TransferObstruction
