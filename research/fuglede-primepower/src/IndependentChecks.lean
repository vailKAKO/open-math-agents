import FugledePrimePower

/-! Replay the registered interpretations and check a nonsymmetric choice of digit positions. -/

namespace FugledePrimePowerReview

open FugledePrimePower Finset Polynomial

theorem registered_common :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H2 ↔
      ∀ N : ℕ, NeZero N → CommonAt N := common_registration

theorem registered_individual :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1.H1 ↔
      ∀ N : ℕ, NeZero N → IndividualAt N := individual_registration

theorem modulus_one : CommonAt 1 := by simpa using commonAt_primePow 2 0 Nat.prime_two

theorem empty_family (p n : ℕ) (hp : p.Prime) (K : Finset (ZMod (p ^ n))) (hK : 0 < K.card) :
    ∃ C : Finset (ZMod (p ^ n)),
      ∀ W ∈ (∅ : Finset (Finset (ZMod (p ^ n)))), TilesWith W C :=
  commonAt_primePow p n hp K.card hK K ∅ rfl (by simp)

theorem signed_phase_wrap :
    literalPhase (0 : ZMod 16) 10 5 = ZMod.stdAddChar (14 : ZMod 16) := by
  rw [literalPhase_eq_stdAddChar]
  exact congrArg (ZMod.stdAddChar (N := 16))
    (show ((0 : ZMod 16) - 10) * 5 = 14 by decide)

private theorem tiles_of_count_one {N : ℕ} (W C : Finset (ZMod N))
    (h : ∀ m : ZMod N,
      (Finset.univ.filter fun q : W × C => q.1.1 + q.2.1 = m).card = 1) :
    TilesWith W C :=
  fun m => (Fintype.existsUnique_iff_card_one _).mpr (h m)

theorem singleton_pair_at_one : TilesWith ({0} : Finset (ZMod 1)) {0} := by
  apply tiles_of_count_one
  decide

theorem singleton_spectrum_consumer :
    ∃ C : Finset (ZMod 16), TilesWith {9} C :=
  individualAt_primePow 2 4 Nat.prime_two {9} {6} (by decide) (by decide) (by
    intro a ha b hb hab
    rw [mem_singleton] at ha hb
    exact (hab (ha.trans hb.symm)).elim)

def spectrum : Finset (ZMod 16) := {0, 2, 8, 10}
def tile : Finset (ZMod 16) := {0, 1, 4, 5}
def shiftedTile : Finset (ZMod 16) := {2, 3, 6, 7}
def family : Finset (Finset (ZMod 16)) := {tile, shiftedTile}
def complement : Finset (ZMod 16) := {0, 2, 8, 10}

private theorem addOrderOf_sixteen (x : ZMod 16) :
    addOrderOf x = 16 / (Nat.gcd 16 x.val) := by
  simpa only [ZMod.natCast_zmod_val] using ZMod.addOrderOf_coe x.val (n := 16) (by decide)

private theorem spectrum_order {a b : ZMod 16} (ha : a ∈ spectrum)
    (hb : b ∈ spectrum) (hne : a ≠ b) : addOrderOf (a - b) = 2 ∨ addOrderOf (a - b) = 8 := by
  rw [addOrderOf_sixteen]
  exact (show ∀ a b : ZMod 16, a ∈ spectrum → b ∈ spectrum → a ≠ b →
    16 / Nat.gcd 16 (a-b).val = 2 ∨ 16 / Nat.gcd 16 (a-b).val = 8 by decide) a b ha hb hne

theorem asymmetric_positions : positions 2 4 spectrum = {0, 2} := by
  ext j
  rw [mem_positions_iff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨_, a, ha, b, hb, hne, hd⟩
    rcases spectrum_order ha hb hne with h | h
    · have e : 2 ^ (j + 1) = (2 : ℕ) ^ (0 + 1) := hd.symm.trans h
      exact Or.inl (Nat.succ.inj (Nat.pow_right_injective (le_refl 2) e))
    · have e : 2 ^ (j + 1) = (2 : ℕ) ^ (2 + 1) := hd.symm.trans h
      exact Or.inr (Nat.succ.inj (Nat.pow_right_injective (le_refl 2) e))
  · rintro (rfl | rfl)
    · refine ⟨by decide, 8, by decide, 0, by decide, by decide, ?_⟩
      rw [sub_zero, addOrderOf_sixteen]
      decide
    · refine ⟨by decide, 2, by decide, 0, by decide, by decide, ?_⟩
      rw [sub_zero, addOrderOf_sixteen]
      decide

private theorem cyclotomic_two : cyclotomic 2 ℤ = 1 + X := by
  simpa [Finset.sum_range_succ] using
    (cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (p := 2) (n := 0) Nat.prime_two)

private theorem cyclotomic_eight : cyclotomic 8 ℤ = 1 + X ^ 4 := by
  simpa [Finset.sum_range_succ] using
    (cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (p := 2) (n := 2) Nat.prime_two)

private theorem tile_mask : mask tile = cyclotomic 2 ℤ * cyclotomic 8 ℤ := by
  rw [cyclotomic_two, cyclotomic_eight]
  simp (disch := decide) only [mask, tile, sum_insert, sum_singleton]
  change (X : ℤ[X]) ^ 0 + (X ^ 1 + (X ^ 4 + X ^ 5)) = _
  ring

private theorem shifted_mask : mask shiftedTile = X ^ 2 * (cyclotomic 2 ℤ * cyclotomic 8 ℤ) := by
  rw [cyclotomic_two, cyclotomic_eight]
  simp (disch := decide) only [mask, shiftedTile, sum_insert, sum_singleton]
  change (X : ℤ[X]) ^ 2 + (X ^ 3 + (X ^ 6 + X ^ 7)) = _
  ring

private theorem orthogonal_of_two_factors (W : Finset (ZMod 16))
    (h2 : cyclotomic 2 ℤ ∣ mask W) (h8 : cyclotomic 8 ℤ ∣ mask W) : OrthogonalOn spectrum W := by
  intro a ha b hb hne
  rcases spectrum_order ha hb hne with h | h
  · simpa only [literalPhase_eq_stdAddChar, characterSum] using
      (cyclotomic_dvd_mask_iff W (a-b) 2 (by decide) h).mp h2
  · simpa only [literalPhase_eq_stdAddChar, characterSum] using
      (cyclotomic_dvd_mask_iff W (a-b) 8 (by decide) h).mp h8

theorem two_set_family_orthogonal : ∀ W ∈ family, W.card = 4 ∧ OrthogonalOn spectrum W := by
  intro W hW
  simp only [family, mem_insert, mem_singleton] at hW
  rcases hW with rfl | rfl
  · refine ⟨by decide, orthogonal_of_two_factors tile ?_ ?_⟩
    · rw [tile_mask]
      exact dvd_mul_right _ _
    · rw [tile_mask]
      exact dvd_mul_left _ _
  · refine ⟨by decide, orthogonal_of_two_factors shiftedTile ?_ ?_⟩
    · rw [shifted_mask]
      exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)
    · rw [shifted_mask]
      exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)

theorem two_set_family_consumer : ∃ C : Finset (ZMod 16), ∀ W ∈ family, TilesWith W C :=
  commonAt_primePow 2 4 Nat.prime_two 4 (by decide) spectrum family (by decide) two_set_family_orthogonal

theorem shared_explicit_complement : TilesWith tile complement ∧ TilesWith shiftedTile complement := by
  exact ⟨tiles_of_count_one tile complement (by decide),
    tiles_of_count_one shiftedTile complement (by decide)⟩

end FugledePrimePowerReview

#print axioms FugledePrimePowerReview.registered_common
#print axioms FugledePrimePowerReview.registered_individual
#print axioms FugledePrimePowerReview.modulus_one
#print axioms FugledePrimePowerReview.empty_family
#print axioms FugledePrimePowerReview.signed_phase_wrap
#print axioms FugledePrimePowerReview.singleton_pair_at_one
#print axioms FugledePrimePowerReview.singleton_spectrum_consumer
#print axioms FugledePrimePowerReview.asymmetric_positions
#print axioms FugledePrimePowerReview.two_set_family_orthogonal
#print axioms FugledePrimePowerReview.two_set_family_consumer
#print axioms FugledePrimePowerReview.shared_explicit_complement
