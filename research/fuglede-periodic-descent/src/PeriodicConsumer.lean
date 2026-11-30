import PeriodicFuglede
import SaturatedConsumer

/-!
# Native common-family and individual Fuglede clauses for periodic spectra

The restricted clauses below keep the signed complex exponential and the
unique ordered-pair conclusion in the actual imported definitions. The
smaller-modulus result applies at all prime-times-prime-power orders.
-/

namespace FugledePeriodicConsumer

open Finset FugledePrimePower FugledePeriodic FugledeCyclicFibers

theorem exact_H2 :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H2 ↔
      ∀ (N : ℕ) (_ : NeZero N), CommonAt N := common_registration

theorem exact_H1 :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1.H1 ↔
      ∀ (N : ℕ) (_ : NeZero N), IndividualAt N := individual_registration

def PeriodicCommonAt (M d : ℕ) : Prop :=
  let N := M * d
  ∀ (m : ℕ), 0 < m →
    ∀ (Λ : Finset (ZMod N)) (ℬ : Finset (Finset (ZMod N))), Λ.card = m →
      (∀ S ∈ ℬ, S.card = m ∧
        ∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ →
          ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I *
            (((ξ₁.val : ℝ) - (ξ₂.val : ℝ)) * (k.val : ℝ) / (N : ℝ))) = 0) →
      ∀ Λ₀ : Finset (ZMod M), (∀ ξ, ξ ∈ Λ ↔ quotient M d ξ ∈ Λ₀) →
        ∃ B : Finset (ZMod N), ∀ S ∈ ℬ, ∀ x : ZMod N,
          ∃! z : {k // k ∈ S} × {c // c ∈ B}, z.1.1 + z.2.1 = x

def PeriodicIndividualAt (M d : ℕ) : Prop :=
  let N := M * d
  ∀ (W K : Finset (ZMod N)), 0 < W.card → K.card = W.card →
    (∀ ξ₁ ∈ K, ∀ ξ₂ ∈ K, ξ₁ ≠ ξ₂ →
      ∑ w ∈ W, Complex.exp (2 * Real.pi * Complex.I *
        (((ξ₁.val : ℝ) - (ξ₂.val : ℝ)) * (w.val : ℝ) / (N : ℝ))) = 0) →
    ∀ K₀ : Finset (ZMod M), (∀ ξ, ξ ∈ K ↔ quotient M d ξ ∈ K₀) →
      ∃ C : Finset (ZMod N), ∀ x : ZMod N,
        ∃! z : {w // w ∈ W} × {c // c ∈ C}, z.1.1 + z.2.1 = x

theorem periodic_H2_of_small {M d : ℕ} [NeZero M] [NeZero d] (hM : CommonAt M) :
    PeriodicCommonAt M d := by
  intro m hm K family hK hf K₀ hk
  have he : K = periodicSpectrum K₀ := ext fun ξ => (hk ξ).trans (mem_periodicSpectrum K₀ ξ).symm
  subst K
  obtain ⟨C, hC⟩ := common_periodic_complement (d := d) hM K₀
  refine ⟨liftComplement C, fun W hW => ?_⟩
  obtain ⟨hcard, horth⟩ := hf W hW
  exact hC W (hcard.symm ▸ hm) (hK.trans hcard.symm) horth

theorem periodic_H1_of_small {M d : ℕ} [NeZero M] [NeZero d] (hM : CommonAt M) :
    PeriodicIndividualAt M d := by
  intro W K hpos hcard horth K₀ hk
  have he : K = periodicSpectrum K₀ := ext fun ξ => (hk ξ).trans (mem_periodicSpectrum K₀ ξ).symm
  subst K
  obtain ⟨C, hC⟩ := common_periodic_complement (d := d) hM K₀
  exact ⟨liftComplement C, hC W hpos hcard horth⟩

theorem native_H2_periodic_primePow_mul_prime (p q a d : ℕ) [NeZero d]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) : PeriodicCommonAt (p ^ a * q) d := by
  let : NeZero (p ^ a * q) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero⟩
  exact periodic_H2_of_small (FugledeSaturationConsumer.commonAt_primePow_mul_prime p q a hp hq hpq)

theorem native_H1_periodic_primePow_mul_prime (p q a d : ℕ) [NeZero d]
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) : PeriodicIndividualAt (p ^ a * q) d := by
  let : NeZero (p ^ a * q) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero⟩
  exact periodic_H1_of_small (FugledeSaturationConsumer.commonAt_primePow_mul_prime p q a hp hq hpq)

end FugledePeriodicConsumer

#print axioms FugledePeriodicConsumer.exact_H2
#print axioms FugledePeriodicConsumer.exact_H1
#print axioms FugledePeriodicConsumer.PeriodicCommonAt
#print axioms FugledePeriodicConsumer.PeriodicIndividualAt
#print axioms FugledePeriodicConsumer.periodic_H2_of_small
#print axioms FugledePeriodicConsumer.periodic_H1_of_small
#print axioms FugledePeriodicConsumer.native_H2_periodic_primePow_mul_prime
#print axioms FugledePeriodicConsumer.native_H1_periodic_primePow_mul_prime
