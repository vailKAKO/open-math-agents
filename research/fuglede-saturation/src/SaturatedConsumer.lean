import SaturatedFuglede
import TwoPrimePowerFuglede

/-!
# Registered Fuglede formulas on the saturated and prime-times-prime-power domains

The equivalences below import the merged `H2` and `H1` definitions. Their
domain-restricted conclusions retain the signed representative phase and the
ordered pair in the unique-sum requirement.
-/

namespace FugledeSaturationConsumer

open FugledePrimePower FugledeSaturation FugledeFibers

theorem exact_H2 :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H2 ↔
      ∀ (N : ℕ) (_ : NeZero N), CommonAt N := common_registration

theorem exact_H1 :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1.H1 ↔
      ∀ (N : ℕ) (_ : NeZero N), IndividualAt N := individual_registration

theorem native_H2_saturated (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    let N := p ^ a * q ^ b
    ∀ (m : ℕ), 0 < m → q ^ b ∣ m →
      ∀ (Λ : Finset (ZMod N)) (ℬ : Finset (Finset (ZMod N))), Λ.card = m →
        (∀ S ∈ ℬ, S.card = m ∧
          ∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ →
            ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I *
              (((ξ₁.val : ℝ) - (ξ₂.val : ℝ)) * (k.val : ℝ) / (N : ℝ))) = 0) →
        ∃ B : Finset (ZMod N), ∀ S ∈ ℬ, ∀ x : ZMod N,
          ∃! z : {k // k ∈ S} × {c // c ∈ B}, z.1.1 + z.2.1 = x := by
  intro N m hm hdiv K family hK hf
  let e := coordinates p q a b hp hq hpq
  obtain ⟨C, hC⟩ := common_saturated_complement p q a b hp hq hpq K
  refine ⟨liftComplement e C, fun W hW => ?_⟩
  obtain ⟨hcard, horth⟩ := hf W hW
  exact hC W (hcard.symm ▸ hm) (hK.trans hcard.symm) (by rwa [hcard]) horth

theorem native_H1_saturated (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    let N := p ^ a * q ^ b
    ∀ (W K : Finset (ZMod N)), 0 < W.card → K.card = W.card → q ^ b ∣ W.card →
      (∀ ξ₁ ∈ K, ∀ ξ₂ ∈ K, ξ₁ ≠ ξ₂ →
        ∑ w ∈ W, Complex.exp (2 * Real.pi * Complex.I *
          (((ξ₁.val : ℝ) - (ξ₂.val : ℝ)) * (w.val : ℝ) / (N : ℝ))) = 0) →
      ∃ C : Finset (ZMod N), ∀ x : ZMod N,
        ∃! z : {w // w ∈ W} × {c // c ∈ C}, z.1.1 + z.2.1 = x := by
  intro N W K hpos hcard hdiv horth
  let e := coordinates p q a b hp hq hpq
  obtain ⟨C, hC⟩ := common_saturated_complement p q a b hp hq hpq K
  exact ⟨liftComplement e C, hC W hpos hcard hdiv horth⟩

/-- When the second prime has exponent one, the two proved cases cover every size. -/
theorem commonAt_primePow_mul_prime (p q a : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : CommonAt (p ^ a * q) := by
  have hcases : CommonAt (p ^ a * q ^ 1) := by
    intro m hm K family hK hf
    by_cases hdiv : q ∣ m
    · exact native_H2_saturated p q a 1 hp hq hpq m hm
        (by simpa only [pow_one] using hdiv) K family hK hf
    · obtain ⟨C, hC⟩ := FugledeTwoPrimePower.common_complement p q a 1 hp hq hpq K
      refine ⟨C, fun W hW => ?_⟩
      obtain ⟨hcard, horth⟩ := hf W hW
      exact hC W (hK.trans hcard.symm) (by rwa [hcard]) horth
  simpa only [pow_one] using hcases

theorem native_H2_primePow_mul_prime (p q a : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    let N := p ^ a * q
    ∀ (m : ℕ), 0 < m →
      ∀ (Λ : Finset (ZMod N)) (ℬ : Finset (Finset (ZMod N))), Λ.card = m →
        (∀ S ∈ ℬ, S.card = m ∧
          ∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ →
            ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I *
              (((ξ₁.val : ℝ) - (ξ₂.val : ℝ)) * (k.val : ℝ) / (N : ℝ))) = 0) →
        ∃ B : Finset (ZMod N), ∀ S ∈ ℬ, ∀ x : ZMod N,
          ∃! z : {k // k ∈ S} × {c // c ∈ B}, z.1.1 + z.2.1 = x :=
  commonAt_primePow_mul_prime p q a hp hq hpq

theorem native_H1_primePow_mul_prime (p q a : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    let N := p ^ a * q
    ∀ (W K : Finset (ZMod N)), 0 < W.card → K.card = W.card →
      (∀ ξ₁ ∈ K, ∀ ξ₂ ∈ K, ξ₁ ≠ ξ₂ →
        ∑ w ∈ W, Complex.exp (2 * Real.pi * Complex.I *
          (((ξ₁.val : ℝ) - (ξ₂.val : ℝ)) * (w.val : ℝ) / (N : ℝ))) = 0) →
      ∃ C : Finset (ZMod N), ∀ x : ZMod N,
        ∃! z : {w // w ∈ W} × {c // c ∈ C}, z.1.1 + z.2.1 = x :=
  individual_of_common (commonAt_primePow_mul_prime p q a hp hq hpq)

end FugledeSaturationConsumer

#print axioms FugledeSaturationConsumer.exact_H2
#print axioms FugledeSaturationConsumer.exact_H1
#print axioms FugledeSaturationConsumer.native_H2_saturated
#print axioms FugledeSaturationConsumer.native_H1_saturated
#print axioms FugledeSaturationConsumer.commonAt_primePow_mul_prime
#print axioms FugledeSaturationConsumer.native_H2_primePow_mul_prime
#print axioms FugledeSaturationConsumer.native_H1_primePow_mul_prime
