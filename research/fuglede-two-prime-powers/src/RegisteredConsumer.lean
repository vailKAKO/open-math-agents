import TwoPrimePowerFuglede
import RepeatedPrimeControls

/-! Replay the complete restricted clauses using the actual registered imports,
with the signed representative phase and the unique ordered-pair conclusion. -/

namespace FugledeTwoPrimePowerConsumer

open Finset FugledePrimePower FugledeTwoPrimePower Polynomial

theorem exact_H2 :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H2 ↔
      ∀ (N : ℕ) (_ : NeZero N), CommonAt N := common_registration

theorem exact_H1 :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1.H1 ↔
      ∀ (N : ℕ) (_ : NeZero N), IndividualAt N := individual_registration

theorem native_H2_twoPrimePowers (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    let N := p ^ a * q ^ b
    ∀ (m : ℕ), 0 < m → (¬q ∣ m) →
      ∀ (Λ : Finset (ZMod N)) (ℬ : Finset (Finset (ZMod N))), Λ.card = m →
        (∀ S ∈ ℬ, S.card = m ∧
          ∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ →
            ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I *
              (((ξ₁.val : ℝ) - (ξ₂.val : ℝ)) * (k.val : ℝ) / (N : ℝ))) = 0) →
        ∃ B : Finset (ZMod N), ∀ S ∈ ℬ, ∀ x : ZMod N,
          ∃! z : {k // k ∈ S} × {c // c ∈ B}, z.1.1 + z.2.1 = x := by
  intro N m _ hm K family hK hf
  obtain ⟨C, hC⟩ := common_complement p q a b hp hq hpq K
  refine ⟨C, fun W hW => ?_⟩
  obtain ⟨hcard, horth⟩ := hf W hW
  exact hC W (hK.trans hcard.symm) (by simpa only [hcard] using hm) horth

theorem native_H1_twoPrimePowers (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    let N := p ^ a * q ^ b
    ∀ (W K : Finset (ZMod N)), 0 < W.card → K.card = W.card → (¬q ∣ W.card) →
      (∀ ξ₁ ∈ K, ∀ ξ₂ ∈ K, ξ₁ ≠ ξ₂ →
        ∑ w ∈ W, Complex.exp (2 * Real.pi * Complex.I *
          (((ξ₁.val : ℝ) - (ξ₂.val : ℝ)) * (w.val : ℝ) / (N : ℝ))) = 0) →
      ∃ C : Finset (ZMod N), ∀ x : ZMod N,
        ∃! z : {w // w ∈ W} × {c // c ∈ C}, z.1.1 + z.2.1 = x := by
  intro N W K _ hcard hnd horth
  obtain ⟨C, hC⟩ := common_complement p q a b hp hq hpq K
  exact ⟨C, hC W hcard hnd horth⟩

theorem repeated_two_family :
    ∃ C : Finset (ZMod 36), ∀ W ∈ RepeatedPrimeControls.family, TilesWith W C :=
  native_H2_twoPrimePowers 3 2 2 2 Nat.prime_three Nat.prime_two (by decide)
    3 (by decide) (by decide) RepeatedPrimeControls.spectrum RepeatedPrimeControls.family
    RepeatedPrimeControls.family_parameters.2.2.2.2.2.2.1
    RepeatedPrimeControls.family_hypotheses

/-- Both mixed cyclotomic orders occur in native differences, and both give
the order-nine divisor in characteristic two. -/
theorem repeated_two_factors (W : Finset (ZMod 36)) (hW : W ∈ RepeatedPrimeControls.family)
    (i : ℕ) (hi : i = 1 ∨ i = 2) :
    cyclotomic (3 ^ 2 * 2 ^ i) ℤ ∣ mask W ∧
      cyclotomic 9 (ZMod 2) ∣ (mask W).map (Int.castRingHom (ZMod 2)) := by
  obtain ⟨h0, h1, h2, hord1, hord2⟩ := RepeatedPrimeControls.spectrum_mixed_orders
  have horth := (RepeatedPrimeControls.family_hypotheses W hW).2
  have hd : cyclotomic (3 ^ 2 * 2 ^ i) ℤ ∣ mask W := by
    rcases hi with rfl | rfl
    · apply (cyclotomic_dvd_mask_iff W (2 - 0) 18 (by decide) hord2).mpr
      simpa only [literalPhase_eq_stdAddChar, characterSum] using horth 2 h2 0 h0 (by decide)
    · apply (cyclotomic_dvd_mask_iff W (1 - 0) 36 (by decide) hord1).mpr
      simpa only [literalPhase_eq_stdAddChar, characterSum] using horth 1 h1 0 h0 (by decide)
  exact ⟨hd, cyclotomic_projection_divisor (i := i) (j := 1)
    Nat.prime_three Nat.prime_two (by decide) (mask W) hd⟩

private theorem singleton_orthogonal {N : ℕ} (k w : ZMod N) :
    OrthogonalOn {k} {w} := by
  intro x hx y hy hxy
  exact (hxy ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim

theorem left_exponent_zero :
    ∃ C : Finset (ZMod 4), TilesWith ({1} : Finset (ZMod 4)) C :=
  native_H1_twoPrimePowers 3 2 0 2 Nat.prime_three Nat.prime_two (by decide)
    {1} {0} (by decide) (by decide) (by decide) (singleton_orthogonal 0 1)

theorem right_exponent_zero :
    ∃ C : Finset (ZMod 9), TilesWith ({1} : Finset (ZMod 9)) C :=
  native_H1_twoPrimePowers 3 2 2 0 Nat.prime_three Nat.prime_two (by decide)
    {1} {0} (by decide) (by decide) (by decide) (singleton_orthogonal 0 1)

theorem empty_family_with_size_not_dividing :
    ¬ 5 ∣ (36 : ℕ) ∧ ∃ C : Finset (ZMod 36),
      ∀ W ∈ (∅ : Finset (Finset (ZMod 36))), TilesWith W C := by
  refine ⟨by decide, ?_⟩
  exact native_H2_twoPrimePowers 3 2 2 2 Nat.prime_three Nat.prime_two (by decide)
    5 (by decide) (by decide) {0, 1, 2, 3, 4} ∅ (by decide)
    (fun W hW => (notMem_empty W hW).elim)

theorem right_prime_divides_collision :
    2 ∣ RepeatedPrimeControls.excludedTile.card ∧
      OrthogonalOn RepeatedPrimeControls.excludedSpectrum RepeatedPrimeControls.excludedTile ∧
      ¬ Set.InjOn (reduceLeft (3 ^ 2) (2 ^ 2))
        (RepeatedPrimeControls.excludedTile : Set (ZMod 36)) := by
  obtain ⟨_, _, _, hdiv, hort⟩ := RepeatedPrimeControls.excluded_spectral_pair
  exact ⟨hdiv, hort, RepeatedPrimeControls.excluded_projection_collision.2⟩

end FugledeTwoPrimePowerConsumer

#print axioms FugledeTwoPrimePowerConsumer.exact_H2
#print axioms FugledeTwoPrimePowerConsumer.exact_H1
#print axioms FugledeTwoPrimePowerConsumer.native_H2_twoPrimePowers
#print axioms FugledeTwoPrimePowerConsumer.native_H1_twoPrimePowers
#print axioms FugledeTwoPrimePowerConsumer.repeated_two_family
#print axioms FugledeTwoPrimePowerConsumer.repeated_two_factors
#print axioms FugledeTwoPrimePowerConsumer.left_exponent_zero
#print axioms FugledeTwoPrimePowerConsumer.right_exponent_zero
#print axioms FugledeTwoPrimePowerConsumer.empty_family_with_size_not_dividing
#print axioms FugledeTwoPrimePowerConsumer.right_prime_divides_collision
