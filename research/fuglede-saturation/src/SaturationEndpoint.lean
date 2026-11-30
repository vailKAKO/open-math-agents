import SaturatedConsumer

/-! Independent native consumers for saturation, divisibility, and degenerate exponents. -/

namespace FugledeSaturationEndpoint
open Finset FugledePrimePower FugledeSaturation FugledeFibers

/-- One ambient witness supported on the horizontal subgroup works for every
family sharing K, including the empty family. -/
theorem fixed_before_family (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (K : Finset (ZMod (p^a*q^b))) :
    let e := coordinates p q a b hp hq hne
    ∃ B : Finset (ZMod (p^a*q^b)), (∀ z ∈ B, (e z).2=0) ∧
      ∀ F : Finset (Finset (ZMod (p^a*q^b))), ∀ W ∈ F,
        0 < W.card → K.card=W.card → q^b ∣ W.card → OrthogonalOn K W → TilesWith W B := by
  let e := coordinates p q a b hp hq hne
  obtain ⟨C, hw⟩ := common_saturated_complement p q a b hp hq hne K
  exact ⟨liftComplement e C, fun z hz => ((mem_liftComplement e C z).mp hz).2,
    fun _F W _hWF => hw W⟩

/-- An inhabited spectral pair in the saturated domain forces the divisibility
that would be invalid as an extra assumption on an arbitrary family's size. -/
theorem compatible_size_divides (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (W K : Finset (ZMod (p^a*q^b))) (hpW : 0<W.card) (hK : K.card=W.card)
    (hfull : q^b ∣ W.card) (ho : OrthogonalOn K W) : W.card ∣ p^a*q^b := by
  classical
  obtain ⟨E,hE,_,hW⟩ := common_fiber_spectra p q a b hp hq hne K
  have heq := (hW W hpW hK hfull ho).1
  have hle : (primaryPositions p a K).card ≤ a := by
    simpa only [primaryPositions, card_range] using
      (Finset.card_le_card (Finset.filter_subset
        (fun j => Polynomial.cyclotomic (p^(j+1)) ℤ ∣ mask K) (range a)))
  have hd : p^(primaryPositions p a K).card ∣ p^a := pow_dvd_pow _ hle
  rw [heq,hE,mul_comm (q^b)]
  exact Nat.mul_dvd_mul_right hd (q^b)

theorem size_twenty_empty_only (K : Finset (ZMod 36)) (hK : K.card=20) :
    (∀ W : Finset (ZMod 36), W.card=20 → ¬ OrthogonalOn K W) ∧
      (∃ C : Finset (ZMod 36), ∀ W ∈ (∅ : Finset (Finset (ZMod 36))), TilesWith W C) := by
  constructor
  · intro W hW ho
    have d := compatible_size_divides 3 2 2 2 (by decide) (by decide) (by decide) W K
      (hW.symm ▸ show 0<20 by decide) (hK.trans hW.symm)
      (hW.symm ▸ show 2^2 ∣ 20 by decide) ho
    rw [hW, show (3^2*2^2 : ℕ) = 36 by decide] at d
    exact (show ¬ (20 : ℕ) ∣ 36 by decide) d
  · exact FugledeSaturationConsumer.native_H2_saturated 3 2 2 2 (by decide) (by decide)
      (by decide) 20 (by decide) (by decide) K ∅ hK (by simp)

theorem retained_exponent_zero (p q b : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (W K : Finset (ZMod (p^0*q^b))) (hpW : 0<W.card) (hK : K.card=W.card)
    (hfull : q^b ∣ W.card) (ho : OrthogonalOn K W) : W.card = q^b := by
  classical
  obtain ⟨E,hE,_,hW⟩ := common_fiber_spectra p q 0 b hp hq hne K
  have heq := (hW W hpW hK hfull ho).1
  change E.card = p^(primaryPositions p 0 K).card at hE
  rw [heq, hE]
  simp only [primaryPositions, range_zero, filter_empty, card_empty, pow_zero, mul_one]

theorem saturated_exponent_zero (p q a : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    CommonAt (p^a*q^0) := by
  intro m hm K F hK hf
  exact FugledeSaturationConsumer.native_H2_saturated p q a 0 hp hq hne m hm
    (by simp) K F hK hf

end FugledeSaturationEndpoint

#print axioms FugledeSaturationEndpoint.fixed_before_family
#print axioms FugledeSaturationEndpoint.compatible_size_divides
#print axioms FugledeSaturationEndpoint.size_twenty_empty_only
#print axioms FugledeSaturationEndpoint.retained_exponent_zero
#print axioms FugledeSaturationEndpoint.saturated_exponent_zero
