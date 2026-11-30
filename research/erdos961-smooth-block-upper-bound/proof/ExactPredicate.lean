import Intermediate

/-! The unconditional bound for the exact native smooth-block predicate. -/

open Filter

namespace Erdos961Gap

theorem native_smooth_block_bound :
    ∀ᶠ k : ℕ in atTop, Erdos961.Erdos961Prop k (blockLength k) := by
  filter_upwards [hasLargeFactor_near, hasLargeFactor_intermediate, hasLargeFactor_far]
    with k hnear hmiddle hfar
  apply (native_iff k (blockLength k)).2
  intro u hku
  by_cases hsmall : (u : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) ^ 8
  · exact hnear u hku hsmall
  · by_cases hlarge : (k : ℝ) ^ (5 / 3 : ℝ) ≤ u
    · exact hfar u hku hlarge
    · exact hmiddle u hku (le_of_not_ge hsmall) (le_of_not_ge hlarge)

theorem native_exists_short_block :
    ∀ᶠ k : ℕ in atTop, ∃ t : ℕ, Erdos961.Erdos961Prop k t ∧ (t : ℝ) < 3 * k / Real.log k := by
  filter_upwards [native_smooth_block_bound, blockLength_bounds] with k hk hsize
  exact ⟨blockLength k, hk, hsize.2.2.2.2⟩

/-- The least admissible block length, expressed without a proof-dependent choice. -/
noncomputable def minimalLength (k : ℕ) : ℕ :=
  sInf {t | Erdos961.Erdos961Prop k t}

theorem minimalLength_lt_three :
    ∀ᶠ k : ℕ in atTop, (minimalLength k : ℝ) < 3 * k / Real.log k := by
  filter_upwards [native_exists_short_block] with k hk
  obtain ⟨t, ht, hsize⟩ := hk
  exact (show (minimalLength k : ℝ) ≤ t by
    exact_mod_cast Nat.sInf_le (show t ∈ {t | Erdos961.Erdos961Prop k t} from ht)).trans_lt hsize

#print axioms native_smooth_block_bound
#print axioms native_exists_short_block
#print axioms minimalLength_lt_three

end Erdos961Gap
