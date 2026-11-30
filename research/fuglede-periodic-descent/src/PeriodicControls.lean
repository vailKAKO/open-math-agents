import FugledePrimePower

/-!
# A periodic spectrum with two nontranslate tiles in `ZMod 36`

The two tiles are rectangular grids with side lengths two and three. Their
short steps differ, but each difference of frequencies kills one of the two
geometric sums for each grid. The private grid argument is adapted from
`unit_20261130_1358/aux_controls/SaturatedControls.lean`.
-/

namespace FugledePeriodicControls

open Finset FugledePrimePower

def baseSpectrum : Finset (ZMod 18) := {0, 1, 2}
def K : Finset (ZMod 36) := {0, 1, 2, 18, 19, 20}
def W0 : Finset (ZMod 36) := {0, 1, 12, 13, 24, 25}
def W1 : Finset (ZMod 36) := {0, 3, 12, 15, 24, 27}
def family : Finset (Finset (ZMod 36)) := {W0, W1}
def C : Finset (ZMod 36) := {0, 2, 4, 6, 8, 10}

theorem baseSpectrum_card : baseSpectrum.card = 3 := by decide

theorem K_card : K.card = 6 := by decide

theorem family_card : family.card = 2 := by decide

/-- The size has strictly intermediate valuations at both primes dividing 36. -/
theorem intermediate_valuations :
    2 ∣ K.card ∧ ¬ 4 ∣ K.card ∧ 3 ∣ K.card ∧ ¬ 9 ∣ K.card := by decide

private theorem geom_vanish (x : ZMod 36) (n : ℕ) (hne : x ≠ 0) (hper : n • x = 0) :
    ∑ j ∈ range n, ZMod.stdAddChar x ^ j = 0 := by
  have h1 : ZMod.stdAddChar x ≠ 1 := by
    intro h
    apply hne
    apply ZMod.injective_stdAddChar
    rwa [AddChar.map_zero_eq_one]
  have hpow : ZMod.stdAddChar x ^ n = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, hper, AddChar.map_zero_eq_one]
  have h := geom_sum_mul (ZMod.stdAddChar x) n
  rw [hpow, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h1)

private def gridPoint (u v : ZMod 36) (ij : ℕ × ℕ) : ZMod 36 :=
  ij.1 • u + ij.2 • v

private theorem orthogonal_grid (W : Finset (ZMod 36)) (r s : ℕ) (u v : ZMod 36)
    (hgrid : W = (range r ×ˢ range s).image (gridPoint u v))
    (hcard : W.card = r * s)
    (hchar : ∀ a ∈ K, ∀ b ∈ K, a ≠ b →
      ((a - b) * u ≠ 0 ∧ r • ((a - b) * u) = 0) ∨
      ((a - b) * v ≠ 0 ∧ s • ((a - b) * v) = 0)) : OrthogonalOn K W := by
  have hinj : Set.InjOn (gridPoint u v) (↑(range r ×ˢ range s) : Set (ℕ × ℕ)) :=
    card_image_iff.mp (by rw [← hgrid, hcard, card_product, card_range, card_range])
  intro a ha b hb hab
  calc
    _ = (∑ i ∈ range r, ZMod.stdAddChar ((a - b) * u) ^ i) *
        (∑ j ∈ range s, ZMod.stdAddChar ((a - b) * v) ^ j) := by
      rw [hgrid, sum_image hinj, sum_mul]
      simp only [sum_product, gridPoint, literalPhase_eq_stdAddChar, mul_add,
        AddChar.map_add_eq_mul, mul_smul_comm, AddChar.map_nsmul_eq_pow, mul_sum]
    _ = 0 := by
      rcases hchar a ha b hb hab with ⟨hne, hper⟩ | ⟨hne, hper⟩
      · rw [geom_vanish _ r hne hper, zero_mul]
      · rw [geom_vanish _ s hne hper, mul_zero]

theorem orthogonal_W0 : OrthogonalOn K W0 :=
  orthogonal_grid W0 2 3 1 12 (by decide) (by decide) (by decide)

theorem orthogonal_W1 : OrthogonalOn K W1 :=
  orthogonal_grid W1 2 3 3 12 (by decide) (by decide) (by decide)

theorem family_hypotheses : ∀ W ∈ family, W.card = 6 ∧ OrthogonalOn K W := by
  intro W hW
  rcases mem_insert.mp hW with rfl | hW
  · exact ⟨by decide, orthogonal_W0⟩
  · rw [mem_singleton.mp hW]
    exact ⟨by decide, orthogonal_W1⟩

theorem not_translates : ∀ t : ZMod 36, W0.image (fun w => t + w) ≠ W1 := by decide

private theorem tiles_of_count_one (W : Finset (ZMod 36))
    (h : ∀ x : ZMod 36, (univ.filter fun z : W × C => z.1.1 + z.2.1 = x).card = 1) :
    TilesWith W C :=
  fun x => (Fintype.existsUnique_iff_card_one _).mpr (h x)

theorem common_explicit_complement : TilesWith W0 C ∧ TilesWith W1 C :=
  ⟨tiles_of_count_one _ (by decide), tiles_of_count_one _ (by decide)⟩

end FugledePeriodicControls

#print axioms FugledePeriodicControls.baseSpectrum
#print axioms FugledePeriodicControls.K
#print axioms FugledePeriodicControls.W0
#print axioms FugledePeriodicControls.W1
#print axioms FugledePeriodicControls.family
#print axioms FugledePeriodicControls.C
#print axioms FugledePeriodicControls.baseSpectrum_card
#print axioms FugledePeriodicControls.K_card
#print axioms FugledePeriodicControls.family_card
#print axioms FugledePeriodicControls.intermediate_valuations
#print axioms FugledePeriodicControls.orthogonal_W0
#print axioms FugledePeriodicControls.orthogonal_W1
#print axioms FugledePeriodicControls.family_hypotheses
#print axioms FugledePeriodicControls.not_translates
#print axioms FugledePeriodicControls.common_explicit_complement
