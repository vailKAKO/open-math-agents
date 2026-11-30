import SaturatedConsumer
import SaturatedControls

/-! Concrete checks against the native orthogonality and tiling predicates. -/

namespace FugledeSaturationTests

open Finset FugledePrimePower FugledeSaturation FugledeFibers FugledeSaturationConsumer
open FugledeSaturatedControls

private def crt36 : ZMod 36 ≃+ ZMod 9 × ZMod 4 :=
  coordinates 3 2 2 2 Nat.prime_three Nat.prime_two (by decide)

private theorem crt36_snd (x : ZMod 36) : (crt36 x).2 = projection x := rfl

theorem repeated_family_native : ∃ C : Finset (ZMod 36), ∀ W ∈ family, TilesWith W C :=
  native_H2_saturated 3 2 2 2 Nat.prime_three Nat.prime_two (by decide)
    12 (by decide) (by decide) K family K_card family_hypotheses

theorem repeated_family_common_fiber_spectrum :
    ∃ E : Finset (ZMod 9), E.card = 3 ∧
      ∀ W ∈ family, ∀ r : ZMod 4,
        (fiber crt36 W r).card = 3 ∧ OrthogonalOn E (fiber crt36 W r) := by
  obtain ⟨E, _, _, hspec⟩ := common_fiber_spectra 3 2 2 2 Nat.prime_three Nat.prime_two
    (by decide) K
  have hf (W : Finset (ZMod 36)) (hW : W ∈ family) :
      12 = 4 * E.card ∧ ∀ r : ZMod 4,
        (fiber crt36 W r).card = E.card ∧ OrthogonalOn E (fiber crt36 W r) := by
    obtain ⟨hcard, horth⟩ := family_hypotheses W hW
    have h := hspec W (hcard.symm ▸ (by decide : 0 < (12 : ℕ)))
      (K_card.trans hcard.symm) (hcard.symm ▸ (by decide : (4 : ℕ) ∣ 12)) horth
    rw [hcard] at h
    exact h
  have hsize := (hf W0 (mem_insert_self _ _)).1
  have hE : E.card = 3 := by omega
  exact ⟨E, hE, fun W hW r => by simpa only [hE] using (hf W hW).2 r⟩

theorem intermediate_no_horizontal_complement (C : Finset (ZMod 36))
    (hC : ∀ c ∈ C, (crt36 c).2 = 0) : ¬ TilesWith intermediateTile C := by
  intro htile
  obtain ⟨⟨w, c⟩, hs, _⟩ := htile 1
  have hcoords : crt36 (w.val + c.val) = crt36 1 := congrArg crt36 hs
  rw [map_add] at hcoords
  have hw1 : (crt36 w.val).2 = 1 := by
    have hone : (crt36 (1 : ZMod 36)).2 = (1 : ZMod 4) := rfl
    simpa only [Prod.snd_add, hC c.val c.property, add_zero, hone] using congrArg Prod.snd hcoords
  have hw : (crt36 w.val).2 ∈ ({0, 2} : Finset (ZMod 4)) := by
    rw [crt36_snd, ← intermediate_fibers.1]
    exact mem_image_of_mem _ w.property
  exact (by decide : (1 : ZMod 4) ∉ ({0, 2} : Finset (ZMod 4))) (hw1 ▸ hw)

private theorem singleton_orthogonal {N : ℕ} (k w : ZMod N) : OrthogonalOn {k} {w} := by
  intro x hx y hy hxy
  exact (hxy ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim

private theorem whole_orthogonal (N : ℕ) [NeZero N] :
    OrthogonalOn (univ : Finset (ZMod N)) univ := by
  intro x _ y _ hxy
  simpa only [literalPhase_eq_stdAddChar, AddChar.mulShift_apply] using
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N (sub_ne_zero.mpr hxy))

theorem left_exponent_zero :
    ∃ C : Finset (ZMod 4), TilesWith (univ : Finset (ZMod 4)) C :=
  native_H1_saturated 3 2 0 2 Nat.prime_three Nat.prime_two (by decide)
    univ univ (by decide) rfl (by decide) (whole_orthogonal 4)

theorem right_exponent_zero :
    ∃ C : Finset (ZMod 9), TilesWith ({1} : Finset (ZMod 9)) C :=
  native_H1_saturated 3 2 2 0 Nat.prime_three Nat.prime_two (by decide)
    {1} {0} (by decide) (by decide) (by decide) (singleton_orthogonal 0 1)

theorem empty_family_with_size_not_dividing :
    ¬ 8 ∣ (36 : ℕ) ∧ ∃ C : Finset (ZMod 36),
      ∀ W ∈ (∅ : Finset (Finset (ZMod 36))), TilesWith W C := by
  refine ⟨by decide, ?_⟩
  exact native_H2_saturated 3 2 2 2 Nat.prime_three Nat.prime_two (by decide)
    8 (by decide) (by decide) {0, 1, 2, 3, 4, 5, 6, 7} ∅ (by decide)
    (fun W hW => (notMem_empty W hW).elim)

theorem primePow_mul_prime_both_size_cases :
    (∃ C : Finset (ZMod 18), TilesWith ({1} : Finset (ZMod 18)) C) ∧
      ∃ C : Finset (ZMod 18), TilesWith (univ : Finset (ZMod 18)) C := by
  have h := native_H1_primePow_mul_prime 3 2 2 Nat.prime_three Nat.prime_two (by decide)
  exact ⟨h {1} {0} (by decide) (by decide) (singleton_orthogonal 0 1),
    h univ univ (by decide) rfl (whole_orthogonal 18)⟩

end FugledeSaturationTests

#print axioms FugledeSaturationTests.repeated_family_native
#print axioms FugledeSaturationTests.repeated_family_common_fiber_spectrum
#print axioms FugledeSaturationTests.intermediate_no_horizontal_complement
#print axioms FugledeSaturationTests.left_exponent_zero
#print axioms FugledeSaturationTests.right_exponent_zero
#print axioms FugledeSaturationTests.empty_family_with_size_not_dividing
#print axioms FugledeSaturationTests.primePow_mul_prime_both_size_cases
