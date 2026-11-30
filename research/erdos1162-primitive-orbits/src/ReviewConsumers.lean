import NativeConsumer
import PrimitiveControls

/-! The actual registered transfer, its conditional parent, and the all-fixed-point case. -/

namespace Erdos1162Review

open OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H2_R1_H1_R1

def CountingTransfer : Prop :=
  ∃ (C : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ g : ℕ → ℝ, Monotone g →
    (∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))), Group.IsSolvable D →
      (∀ i : Fin n, Nat.card (MulAction.orbit D i) < C) →
      (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n)) →
    ∀ n : ℕ, (Nat.card {A : Subgroup (Equiv.Perm (Fin n)) // Group.IsSolvable A} : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n + K * n * Real.sqrt n)

theorem registered_type : H2 = CountingTransfer := rfl

theorem native_parent (shortOrbits : H1) (count : CountingTransfer) (orderBound : H3) :
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H2_R1.H1 :=
  main shortOrbits (registered_type.mpr count) orderBound

theorem rank_zero_on_fixed_orbits (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n)))
    (hs : Group.IsSolvable D)
    (hfixed : ∀ o : MulAction.orbitRel.Quotient D (Fin n), Nat.card o.orbit = 1) :
    Group.rank D = 0 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨C, hC⟩ := Unit19Native.large_primitive_orbit_rank (one_div_pos.mpr hpos)
  have hb := hC n D hs (fun o => Or.inl (hfixed o))
  have hsmall : (1 / ((n : ℝ) + 1)) * n < 1 := by
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_lt_one hpos).2 (by linarith)
  have hn : Group.rank D < 1 := by exact_mod_cast hb.trans_lt hsmall
  omega

end Erdos1162Review
