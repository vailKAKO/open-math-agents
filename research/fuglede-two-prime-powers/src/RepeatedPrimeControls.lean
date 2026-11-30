import FugledePrimePower

/-!
# A common tiling complement at modulus 36 and a boundary case

Two translates of the order-three subgroup share the spectrum `{0,1,2}`.
Its differences include elements of orders `3^2 * 2^2 = 36` and `3^2 * 2 = 18`.
The final spectral pair has even cardinality. Its two tile elements have the
same residue modulo 9.
-/

namespace RepeatedPrimeControls

open FugledePrimePower Finset

def spectrum : Finset (ZMod 36) := {0, 1, 2}
def tile0 : Finset (ZMod 36) := {0, 12, 24}
def tile1 : Finset (ZMod 36) := {1, 13, 25}
def family : Finset (Finset (ZMod 36)) := {tile0, tile1}
def complement : Finset (ZMod 36) :=
  univ.filter fun c => c.val % 9 ∈ ({0, 1, 2} : Finset ℕ)

theorem family_parameters :
    Nat.Prime 3 ∧ Nat.Prime 2 ∧ (3 : ℕ) ≠ 2 ∧
    3 ^ 2 * 2 ^ 2 = (36 : ℕ) ∧ 0 < (3 : ℕ) ∧ ¬ (2 : ℕ) ∣ 3 ∧
    spectrum.card = 3 ∧ tile0 ≠ tile1 ∧ family.card = 2 := by decide

private theorem order36 (x : ZMod 36) : addOrderOf x = 36 / Nat.gcd 36 x.val := by
  simpa only [ZMod.natCast_zmod_val] using ZMod.addOrderOf_coe x.val (n := 36) (by decide)

theorem spectrum_mixed_orders :
    0 ∈ spectrum ∧ 1 ∈ spectrum ∧ 2 ∈ spectrum ∧
    addOrderOf ((1 : ZMod 36) - 0) = 36 ∧ addOrderOf ((2 : ZMod 36) - 0) = 18 := by
  rw [order36, order36]
  decide

private theorem progression_sum (k t : ZMod 36) (hk : addOrderOf (k * 12) = 3) :
    ZMod.stdAddChar (k * t) +
      (ZMod.stdAddChar (k * (t + 12)) + ZMod.stdAddChar (k * (t + 24))) = 0 := by
  have hp : IsPrimitiveRoot (ZMod.stdAddChar (k * 12)) 3 :=
    hk ▸ primitive_stdAddChar_at (k * 12)
  have hs : 1 + ZMod.stdAddChar (k * 12) + ZMod.stdAddChar (k * 12) ^ 2 = 0 := by
    simpa only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one] using
      hp.geom_sum_eq_zero (by decide)
  have h24 : ZMod.stdAddChar (k * 24) = ZMod.stdAddChar (k * 12) ^ 2 := by
    rw [← AddChar.map_nsmul_eq_pow]
    congr 1
    rw [two_nsmul]
    ring
  simp only [mul_add, AddChar.map_add_eq_mul, h24]
  calc
    _ = ZMod.stdAddChar (k * t) *
        (1 + ZMod.stdAddChar (k * 12) + ZMod.stdAddChar (k * 12) ^ 2) := by ring
    _ = 0 := by rw [hs, mul_zero]

private theorem orthogonal_progression (t : ZMod 36) :
    OrthogonalOn spectrum {t, t + 12, t + 24} := by
  intro a ha b hb hab
  have hk : addOrderOf ((a - b) * 12) = 3 := by
    rw [order36]
    exact (show ∀ x y : ZMod 36, x ∈ spectrum → y ∈ spectrum → x ≠ y →
      36 / Nat.gcd 36 ((x - y) * 12).val = 3 by decide) a b ha hb hab
  have h0 := (show ∀ t : ZMod 36, t ∉ ({t + 12, t + 24} : Finset _) by decide) t
  have h1 := (show ∀ t : ZMod 36, t + 12 ∉ ({t + 24} : Finset _) by decide) t
  simp only [sum_insert h0, sum_insert h1, sum_singleton, literalPhase_eq_stdAddChar]
  exact progression_sum (a - b) t hk

theorem family_hypotheses : ∀ W ∈ family, W.card = 3 ∧ OrthogonalOn spectrum W := by
  intro W hW
  simp only [family, mem_insert, mem_singleton] at hW
  rcases hW with rfl | rfl
  · exact ⟨by decide, orthogonal_progression 0⟩
  · exact ⟨by decide, orthogonal_progression 1⟩

private theorem tiles_of_count_one (W C : Finset (ZMod 36))
    (h : ∀ m : ZMod 36, (univ.filter fun q : W × C => q.1.1 + q.2.1 = m).card = 1) :
    TilesWith W C :=
  fun m => (Fintype.existsUnique_iff_card_one _).mpr (h m)

theorem shared_explicit_complement : TilesWith tile0 complement ∧ TilesWith tile1 complement := by
  exact ⟨tiles_of_count_one tile0 complement (by decide),
    tiles_of_count_one tile1 complement (by decide)⟩

def excludedTile : Finset (ZMod 36) := {0, 9}
def excludedSpectrum : Finset (ZMod 36) := {0, 2}

theorem order_two_character : ZMod.stdAddChar (18 : ZMod 36) = -1 := by
  have ho : addOrderOf (18 : ZMod 36) = 2 := by
    rw [order36]
    decide
  have hp : IsPrimitiveRoot (ZMod.stdAddChar (18 : ZMod 36)) 2 :=
    ho ▸ primitive_stdAddChar_at (18 : ZMod 36)
  exact hp.eq_neg_one_of_two_right

theorem excluded_spectral_pair :
    excludedSpectrum.card = 2 ∧ excludedTile.card = 2 ∧ 0 < excludedTile.card ∧
    2 ∣ excludedTile.card ∧ OrthogonalOn excludedSpectrum excludedTile := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro a ha b hb hab
  have hd : (a - b) * 9 = 18 :=
    (show ∀ x y : ZMod 36, x ∈ excludedSpectrum → y ∈ excludedSpectrum → x ≠ y →
      (x - y) * 9 = 18 by decide) a b ha hb hab
  simp (disch := decide) only [excludedTile, sum_insert, sum_singleton,
    literalPhase_eq_stdAddChar, mul_zero, AddChar.map_zero_eq_one, hd,
    order_two_character, add_neg_cancel]

def projection : ZMod 36 →+* ZMod 9 := ZMod.castHom (by decide : 9 ∣ 36) (ZMod 9)

theorem excluded_projection_collision :
    projection 0 = projection 9 ∧ ¬ Set.InjOn projection (↑excludedTile : Set (ZMod 36)) := by
  have he : projection 0 = projection 9 := by decide
  refine ⟨he, fun hinj => (by decide : (0 : ZMod 36) ≠ 9) ?_⟩
  exact hinj (show (0 : ZMod 36) ∈ excludedTile by decide)
    (show (9 : ZMod 36) ∈ excludedTile by decide) he

end RepeatedPrimeControls

#print axioms RepeatedPrimeControls.spectrum
#print axioms RepeatedPrimeControls.tile0
#print axioms RepeatedPrimeControls.tile1
#print axioms RepeatedPrimeControls.family
#print axioms RepeatedPrimeControls.complement
#print axioms RepeatedPrimeControls.family_parameters
#print axioms RepeatedPrimeControls.spectrum_mixed_orders
#print axioms RepeatedPrimeControls.family_hypotheses
#print axioms RepeatedPrimeControls.shared_explicit_complement
#print axioms RepeatedPrimeControls.excludedTile
#print axioms RepeatedPrimeControls.excludedSpectrum
#print axioms RepeatedPrimeControls.order_two_character
#print axioms RepeatedPrimeControls.excluded_spectral_pair
#print axioms RepeatedPrimeControls.projection
#print axioms RepeatedPrimeControls.excluded_projection_collision
