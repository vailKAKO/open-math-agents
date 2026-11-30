import PeriodicConsumer
import PeriodicControls
import SaturatedControls

/-! Native repeated-prime and boundary controls for the periodic descent. -/

namespace FugledePeriodicTests

open Finset FugledePrimePower FugledePeriodic FugledeCyclicFibers FugledePeriodicConsumer
open FugledePeriodicControls

theorem K_full_preimage : ∀ ξ : ZMod 36, ξ ∈ K ↔ quotient 18 2 ξ ∈ baseSpectrum := by decide

theorem periodic_two_family : ∃ C : Finset (ZMod 36), ∀ W ∈ family, TilesWith W C :=
  native_H2_periodic_primePow_mul_prime 3 2 2 2 Nat.prime_three Nat.prime_two (by decide)
    6 (by decide) K family K_card family_hypotheses baseSpectrum K_full_preimage

theorem repeated_fiber_spectra : ∀ W ∈ family, ∀ r : ZMod 2,
    (fiber (M := 18) W r).card = 3 ∧ OrthogonalOn baseSpectrum (fiber W r) := by
  have hK : K = periodicSpectrum (d := 2) baseSpectrum :=
    ext fun ξ => (K_full_preimage ξ).trans (mem_periodicSpectrum (d := 2) baseSpectrum ξ).symm
  intro W hW r
  obtain ⟨hcard, horth⟩ := family_hypotheses W hW
  have h := common_fiber_spectra (d := 2) baseSpectrum W (hcard.symm ▸ (by decide : 0 < (6 : ℕ)))
    (hK ▸ K_card.trans hcard.symm) (hK ▸ horth) r
  simpa only [baseSpectrum_card] using h

theorem failure_without_full_preimage :
    OrthogonalOn FugledeSaturatedControls.intermediateSpectrum FugledeSaturatedControls.intermediateTile ∧
    (fiber (M := 18) FugledeSaturatedControls.intermediateTile (0 : ZMod 2)).card = 6 ∧
    (fiber (M := 18) FugledeSaturatedControls.intermediateTile (1 : ZMod 2)).card = 0 ∧
    ¬ ∃ L : Finset (ZMod 18), ∀ ξ : ZMod 36,
      ξ ∈ FugledeSaturatedControls.intermediateSpectrum ↔ quotient 18 2 ξ ∈ L := by
  refine ⟨FugledeSaturatedControls.intermediate_spectral_pair.2.2.2.2, by decide, by decide, ?_⟩
  rintro ⟨L, hL⟩
  have hz := (hL 0).mp (by decide)
  have h18 : quotient 18 2 (18 : ZMod 36) = quotient 18 2 (0 : ZMod 36) := by decide
  exact (by decide : (18 : ZMod 36) ∉ FugledeSaturatedControls.intermediateSpectrum)
    ((hL 18).mpr (h18.symm ▸ hz))

private theorem whole_orthogonal (N : ℕ) [NeZero N] :
    OrthogonalOn (univ : Finset (ZMod N)) univ := by
  intro x _ y _ hxy
  simpa only [literalPhase_eq_stdAddChar, AddChar.mulShift_apply] using
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N (sub_ne_zero.mpr hxy))

theorem unit_quotient : ∃ C : Finset (ZMod 4), TilesWith (univ : Finset (ZMod 4)) C := by
  have hsmall : CommonAt 1 := commonAt_primePow 2 0 Nat.prime_two
  exact periodic_H1_of_small (d := 4) hsmall univ univ (by decide) rfl (whole_orthogonal 4)
    univ (fun _ => ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩)

theorem unit_fiber_count : ∃ C : Finset (ZMod 18), TilesWith ({1} : Finset (ZMod 18)) C := by
  have horth : OrthogonalOn ({0} : Finset (ZMod 18)) {1} := by
    intro x hx y hy hxy
    exact (hxy ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
  exact native_H1_periodic_primePow_mul_prime 3 2 2 1 Nat.prime_three Nat.prime_two (by decide)
    {1} {0} (by decide) (by decide) horth {0} (by decide)

theorem empty_family : ¬ 10 ∣ (36 : ℕ) ∧ ∃ B : Finset (ZMod 36),
    ∀ W ∈ (∅ : Finset (Finset (ZMod 36))), TilesWith W B := by
  let L : Finset (ZMod 18) := {0, 1, 2, 3, 4}
  refine ⟨by decide, ?_⟩
  exact native_H2_periodic_primePow_mul_prime 3 2 2 2 Nat.prime_three Nat.prime_two (by decide)
    10 (by decide) (periodicSpectrum (d := 2) L) ∅
    (by rw [card_periodicSpectrum]; decide)
    (fun W hw => (notMem_empty W hw).elim) L (mem_periodicSpectrum L)

end FugledePeriodicTests

#print axioms FugledePeriodicTests.K_full_preimage
#print axioms FugledePeriodicTests.periodic_two_family
#print axioms FugledePeriodicTests.repeated_fiber_spectra
#print axioms FugledePeriodicTests.failure_without_full_preimage
#print axioms FugledePeriodicTests.unit_quotient
#print axioms FugledePeriodicTests.unit_fiber_count
#print axioms FugledePeriodicTests.empty_family
