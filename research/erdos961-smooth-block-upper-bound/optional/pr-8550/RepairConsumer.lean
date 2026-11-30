import FormalConjectures.ErdosProblems.«961»

/-! A conditional consumer on the separately staged 961 file from PR 8550. -/

open Filter

namespace PR8550Test

theorem f_refl (k : ℕ) : Erdos961.f k = Erdos961.f k := rfl

theorem from_admissible_length
    (h : ∀ᶠ k : ℕ in atTop, ∃ n, Erdos961.Erdos961Prop k n ∧ (n:ℝ) < 3*k/Real.log k) :
    type_of% @Erdos961.erdos_961.variants.erdos_upper_bound := by
  filter_upwards [h, eventually_gt_atTop (0:ℕ)] with k h hk
  obtain ⟨n, hn, hlt⟩ := h
  have hs : Erdos961.f k ≤ n := by
    rw [Erdos961.f, if_pos hk]
    exact Nat.sInf_le (show n ∈ {t | Erdos961.Erdos961Prop k t} from hn)
  exact (show (Erdos961.f k : ℝ) ≤ n by exact_mod_cast hs).trans_lt hlt

#print axioms Erdos961.f
#print axioms f_refl
#print axioms from_admissible_length

end PR8550Test
