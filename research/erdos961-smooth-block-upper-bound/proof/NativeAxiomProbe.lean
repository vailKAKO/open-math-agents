import FormalConjectures.ErdosProblems.«961»

/-! Diagnostic of the pinned exact type and its dependence on the source existence lemma. -/

open Nat Filter Real

namespace Erdos961GapProbe

theorem exactType_Iff :
    (type_of% @Erdos961.erdos_961.variants.erdos_upper_bound) ↔
      (∀ᶠ k : ℕ in atTop, (Erdos961.f k : ℝ) < 3 * k / Real.log k) := Iff.rfl

theorem f_reflexive (k : ℕ) : Erdos961.f k = Erdos961.f k := rfl

theorem flooredConsumer
    (ht : ∀ᶠ k : ℕ in atTop, Erdos961.Erdos961Prop k ⌊(11 / (4 : ℝ)) * k / Real.log k⌋₊)
    (hround : ∀ᶠ k : ℕ in atTop, (⌊(11 / (4 : ℝ)) * k / Real.log k⌋₊ : ℝ) <
        3 * k / Real.log k) : type_of% @Erdos961.erdos_961.variants.erdos_upper_bound := by
  classical
  filter_upwards [ht, hround, eventually_gt_atTop (0 : ℕ)] with k hp hr hk
  have hf : Erdos961.f k ≤ ⌊(11 / (4 : ℝ)) * k / Real.log k⌋₊ := by
    rw [Erdos961.f, dif_pos hk]
    exact Nat.find_min' _ hp
  exact (show (Erdos961.f k : ℝ) ≤ (⌊(11 / (4 : ℝ)) * k / Real.log k⌋₊ : ℝ) by exact_mod_cast hf).trans_lt hr

#print axioms Erdos961.Erdos961Prop
#print axioms Erdos961.f
#print axioms f_reflexive
#print axioms exactType_Iff
#print axioms flooredConsumer

end Erdos961GapProbe
