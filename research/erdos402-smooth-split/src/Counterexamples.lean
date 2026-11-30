import OMAReductions.R_Erdos402_erdos_402_R1_H2_R1

/-!
Counterexamples to the diagonal and distinct hypotheses in the reduction from
PR #101199 (vantawhiteout). The cardinality split uses the singleton lemma
from the parent reduction (cosmaticdev, PR #4807).
-/

namespace OMA.Erdos402SmoothAudit

private def powersOfTwo : Finset ℕ := {1, 2, 4, 8, 16}

private def one : Finset ℕ := {1}

private theorem powersOfTwo_small (a : ℕ) (ha : a ∈ powersOfTwo)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ a) : 2 * p < powersOfTwo.card := by
  have hdiv : a ∣ 2 ^ (4 : ℕ) := by
    simp only [powersOfTwo, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
  have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (hd.trans hdiv))
  subst p
  decide

private theorem one_small (a : ℕ) (ha : a ∈ one)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ a) : 2 * p < one.card := by
  have ha1 : a = 1 := Finset.mem_singleton.mp ha
  subst a
  exact (hp.ne_one (Nat.dvd_one.mp hd)).elim

/-- On a positive input, a diagonal pair meets the ratio bound exactly at cardinality one. -/
theorem diagonal_iff_card_one {A : Finset ℕ} {a : ℕ} (h0 : 0 ∉ A) (ha : a ∈ A) :
    ((a.gcd a : ℚ) ≤ (a / A.card : ℚ)) ↔ A.card = 1 := by
  have hapos : (0 : ℚ) < a := by
    exact_mod_cast OMA.R_Erdos402_erdos_402_R1.Glue.pos_of_mem h0 ha
  have hcard : 0 < A.card := Finset.card_pos.mpr ⟨a, ha⟩
  have hcardq : (0 : ℚ) < A.card := by exact_mod_cast hcard
  rw [Nat.gcd_self, le_div_iff₀ hcardq]
  constructor
  · intro h
    have hmul : (a : ℚ) * A.card ≤ (a : ℚ) * 1 := by simpa using h
    have hle : (A.card : ℚ) ≤ 1 := le_of_mul_le_mul_left hmul hapos
    have hle_nat : A.card ≤ 1 := by exact_mod_cast hle
    exact le_antisymm hle_nat hcard
  · intro h
    simp [h]

theorem diagonal_false : ¬ OMA.R_Erdos402_erdos_402_R1_H2_R1.H1 := by
  intro h
  have h0 : 0 ∉ powersOfTwo := by decide
  obtain ⟨a, ha, hle⟩ :=
    h powersOfTwo h0 ⟨1, by decide⟩ (by decide) powersOfTwo_small
  exact (by decide : powersOfTwo.card ≠ 1) ((diagonal_iff_card_one h0 ha).mp hle)

theorem distinct_false : ¬ OMA.R_Erdos402_erdos_402_R1_H2_R1.H2 := by
  intro h
  obtain ⟨a, ha, b, hb, hne, _⟩ :=
    h one (by decide) ⟨1, by decide⟩ (by decide) one_small
  exact hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)

/-- The original witness condition holds on the five-element countermodel. -/
theorem powersOfTwo_witness :
    ∃ a ∈ powersOfTwo, ∃ b ∈ powersOfTwo, a ≠ b ∧ (a.gcd b : ℚ) ≤ (a / powersOfTwo.card : ℚ) := by
  refine ⟨16, by decide, 1, by decide, by decide, ?_⟩
  have hcard : powersOfTwo.card = 5 := by decide
  have hgcd : Nat.gcd 16 1 = 1 := by decide
  rw [hcard, hgcd]
  norm_num

/-- The original witness condition holds on the singleton countermodel. -/
theorem one_witness :
    ∃ a ∈ one, ∃ b ∈ one, (a.gcd b : ℚ) ≤ (a / one.card : ℚ) :=
  ⟨1, by decide, 1, by decide,
    (diagonal_iff_card_one (A := one) (a := 1) (by decide) (by decide)).mpr (by decide)⟩

/-- The first possible non-singleton size under the small-prime condition is five. -/
theorem eq_singleton_of_card_le_four {A : Finset ℕ} (hne : A.Nonempty)
    (hcard : A.card ≤ 4) (hsmall : ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) :
    A = {1} := by
  have hall : ∀ a ∈ A, a = 1 := by
    intro a ha
    by_contra ha1
    have hp := Nat.minFac_prime ha1
    have hp2 := hp.two_le
    have hlt := hsmall a ha a.minFac hp (Nat.minFac_dvd a)
    omega
  obtain ⟨a, ha⟩ := hne
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hall a ha ▸ ha, hall⟩

/-- The remaining distinct-witness obligation, scoped to non-singletons. -/
def NontrivialDistinct : Prop :=
  ∀ (A : Finset ℕ), 0 ∉ A → A.Nonempty → A.gcd id = 1 →
    (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
    2 ≤ A.card →
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ (a.gcd b : ℚ) ≤ (a / A.card : ℚ)

theorem parent_iff_nontrivialDistinct :
    OMA.R_Erdos402_erdos_402_R1.H2 ↔ NontrivialDistinct := by
  constructor
  · intro h A h0 hne hgcd hsmall hc
    obtain ⟨a, ha, b, hb, hle⟩ := h A h0 hne hgcd hsmall
    refine ⟨a, ha, b, hb, ?_, hle⟩
    intro he
    subst b
    have hcard := (diagonal_iff_card_one h0 ha).mp hle
    omega
  · intro h A h0 hne hgcd hsmall
    by_cases hc : A.card = 1
    · exact OMA.R_Erdos402_erdos_402_R1.Glue.card_one A hne hc
    · have hpos := Finset.card_pos.mpr hne
      obtain ⟨a, ha, b, hb, _, hle⟩ := h A h0 hne hgcd hsmall (by omega)
      exact ⟨a, ha, b, hb, hle⟩

end OMA.Erdos402SmoothAudit

#print axioms OMA.Erdos402SmoothAudit.diagonal_iff_card_one
#print axioms OMA.Erdos402SmoothAudit.diagonal_false
#print axioms OMA.Erdos402SmoothAudit.distinct_false
#print axioms OMA.Erdos402SmoothAudit.powersOfTwo_witness
#print axioms OMA.Erdos402SmoothAudit.one_witness
#print axioms OMA.Erdos402SmoothAudit.eq_singleton_of_card_le_four
#print axioms OMA.Erdos402SmoothAudit.parent_iff_nontrivialDistinct
