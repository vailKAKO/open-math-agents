import FugledePrimePower

/-! Full-component saturation permits different incompatible complements for
different spectra of the same size. The count and orthogonality here use the
native Fourier phase and the ordered-pair predicate. -/

namespace FugledeSaturationBoundary
open Finset FugledePrimePower

def steps (u : ZMod 36) : Finset (ZMod 36) :=
  (range 12).image fun j : ℕ => j • u

private theorem steps_orthogonal (Λ : Finset (ZMod 36)) (u : ZMod 36)
    (hc : (steps u).card = 12)
    (hd : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b →
      (a-b)*u ≠ 0 ∧ 12 • ((a-b)*u) = 0) : OrthogonalOn Λ (steps u) := by
  intro a ha b hb hne
  obtain ⟨hn, hp⟩ := hd a ha b hb hne
  let t := (a-b)*u
  have ht : ZMod.stdAddChar t ≠ 1 := by
    intro h
    apply hn
    exact ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm)
  have hpow : ZMod.stdAddChar t ^ 12 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, show 12 • t = 0 from hp, AddChar.map_zero_eq_one]
  have hprod := geom_sum_mul (ZMod.stdAddChar t) 12
  rw [hpow, sub_self] at hprod
  have hsum := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr ht)
  have hi : Set.InjOn (fun j : ℕ => j • u) (↑(range 12) : Set ℕ) :=
    card_image_iff.mp (by simpa only [steps, card_range] using hc)
  rw [steps, sum_image hi]
  simpa only [literalPhase_eq_stdAddChar, mul_smul_comm, AddChar.map_nsmul_eq_pow] using hsum

private theorem forbidden_shift {W C : Finset (ZMod 36)} (ht : TilesWith W C)
    {d c : ZMod 36} (h0 : 0 ∈ W) (hd : d ∈ W) (hn : d ≠ 0) (hc : c ∈ C) :
    c + d ∉ C := by
  intro hcd
  let u : W × C := (⟨d, hd⟩, ⟨c, hc⟩)
  let v : W × C := (⟨0, h0⟩, ⟨c + d, hcd⟩)
  have hu : u.1.val + u.2.val = c + d := add_comm _ _
  have hv : v.1.val + v.2.val = c + d := zero_add _
  have he : u = v := (ht (c + d)).unique hu hv
  exact hn (congrArg (fun x : W × C => x.1.val) he)

private theorem shift_twelve {C : Finset (ZMod 36)} (ht : TilesWith (steps 1) C)
    {c : ZMod 36} (hc : c ∈ C) : c + 12 ∈ C := by
  obtain ⟨⟨⟨w, hw⟩, ⟨d, hd⟩⟩, hs, _⟩ := ht (c + 12)
  change w + d = c + 12 at hs
  by_cases hzero : w = 0
  · subst w
    simpa only [← hs, zero_add] using hd
  · obtain ⟨hm, hn⟩ := (show ∀ z : ZMod 36, z ∈ steps 1 → z ≠ 0 →
        12-z ∈ steps 1 ∧ 12-z ≠ 0 by decide) w hw hzero
    have hde : d = c + (12-w) := by linear_combination hs
    exact (forbidden_shift ht (by decide) hm hn hc (hde ▸ hd)).elim

/-- Both twelve-point sets are admissible, with each other as their spectra. -/
theorem saturated_size_does_not_determine_complement :
    (steps 1).card = 12 ∧ (steps 3).card = 12 ∧ (2^2 : ℕ) ∣ 12 ∧
      OrthogonalOn (steps 3) (steps 1) ∧ OrthogonalOn (steps 1) (steps 3) ∧
      ¬ ∃ C : Finset (ZMod 36), TilesWith (steps 1) C ∧ TilesWith (steps 3) C := by
  refine ⟨by decide, by decide, by decide,
    steps_orthogonal _ _ (by decide) (by decide),
    steps_orthogonal _ _ (by decide) (by decide), ?_⟩
  rintro ⟨C, hI, hG⟩
  obtain ⟨u, _, _⟩ := hI 0
  have hc := u.2.property
  exact forbidden_shift hG (by decide) (show (12 : ZMod 36) ∈ steps 3 by decide)
    (by decide) hc (shift_twelve hI hc)

/-- A horizontal displacement can have a different primitive phase after unscaled projection. -/
theorem crt_preserves_order_not_raw_character :
    ((28 : ZMod 36).val % 9, (28 : ZMod 36).val % 4) = (1,0) ∧
      36 / Nat.gcd 36 28 = 9 ∧ 9 / Nat.gcd 9 1 = 9 ∧
      (28 : ℚ)/36 = 7/9 ∧ (28 : ℚ)/36 ≠ 1/9 :=
  ⟨by decide, by decide, by decide, by norm_num, by norm_num⟩

end FugledeSaturationBoundary

#print axioms FugledeSaturationBoundary.saturated_size_does_not_determine_complement
#print axioms FugledeSaturationBoundary.crt_preserves_order_not_raw_character
