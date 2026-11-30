import Counterexamples

/-! Native consumers and independent boundary checks for the Erdős 402 smooth split. -/

namespace Erdos402Review

open OMA.Erdos402SmoothAudit

theorem exact_leaf_pair :
    (¬ OMA.R_Erdos402_erdos_402_R1_H2_R1.H1) ∧ (¬ OMA.R_Erdos402_erdos_402_R1_H2_R1.H2) :=
  ⟨diagonal_false, distinct_false⟩

theorem original_at_five :
    type_of% (Erdos402.erdos_402 ({1, 2, 4, 8, 16} : Finset ℕ) (by decide) ⟨1, by decide⟩) := by
  obtain ⟨a, ha, b, hb, _, h⟩ := powersOfTwo_witness
  exact ⟨a, ha, b, hb, h⟩

theorem original_at_one :
    type_of% (Erdos402.erdos_402 ({1} : Finset ℕ) (by decide) ⟨1, by decide⟩) :=
  one_witness

theorem original_from_repaired (boyle : OMA.R_Erdos402_erdos_402_R1.H1)
    (smooth : NontrivialDistinct) : type_of% @Erdos402.erdos_402 :=
  OMA.R_Erdos402_erdos_402_R1.main boyle (parent_iff_nontrivialDistinct.mpr smooth)

theorem smooth_excludes_zero {A : Finset ℕ}
    (small : ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) : 0 ∉ A := by
  intro hz
  obtain ⟨p, large, hp⟩ := Nat.exists_infinite_primes A.card
  have impossible := small 0 hz p hp (dvd_zero p)
  omega

theorem zero_diagonal :
    ((Nat.gcd 0 0 : ℚ) ≤ (0 / ({0, 1} : Finset ℕ).card : ℚ)) ∧
      ({0, 1} : Finset ℕ).card ≠ 1 := by norm_num

private def five : Finset ℕ := {1, 2, 4, 8, 16}

private theorem smooth_five (a : ℕ) (ha : a ∈ five) (p : ℕ) (hp : p.Prime) (hd : p ∣ a) :
    2 * p < five.card := by
  have bounds : 0 < a ∧ a < 17 := by
    simp only [five, Finset.mem_insert, Finset.mem_singleton] at ha
    omega
  have hp17 := lt_of_le_of_lt (Nat.le_of_dvd bounds.1 hd) bounds.2
  have checked : ∀ (u v : Fin 17), (u : ℕ) ∈ five → (v : ℕ).Prime →
      (v : ℕ) ∣ (u : ℕ) → 2 * (v : ℕ) < five.card := by decide
  exact checked ⟨a, bounds.2⟩ ⟨p, hp17⟩ ha hp hd

theorem least_nonsingleton_size :
    IsLeast {n : ℕ | ∃ A : Finset ℕ, 0 ∉ A ∧ A.Nonempty ∧ A.gcd id = 1 ∧
      (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) ∧ 2 ≤ A.card ∧ A.card = n} 5 := by
  refine ⟨⟨five, by decide, ⟨1, by decide⟩, by decide, smooth_five, by decide, by decide⟩, ?_⟩
  rintro n ⟨A, _, hne, _, hsmall, hc, rfl⟩
  by_contra! h
  have eq := eq_singleton_of_card_le_four hne (by omega) hsmall
  rw [eq, Finset.card_singleton] at hc
  omega

end Erdos402Review
