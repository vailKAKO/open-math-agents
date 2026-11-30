import FugledePrimePower

/-!
# Common spectra and saturation of the four fibers in `ZMod 36`

The two twelve-point sets have different arrangements modulo nine and a common
spectrum. Each has three points over every residue modulo four. The last
six-point spectral pair has two empty fibers at the same modulus.
-/

namespace FugledeSaturatedControls

open Finset FugledePrimePower

def K : Finset (ZMod 36) := {0, 4, 8, 9, 13, 17, 18, 22, 26, 27, 31, 35}
def W0 : Finset (ZMod 36) := {0, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33}
def W1 : Finset (ZMod 36) := {0, 1, 2, 3, 12, 13, 14, 15, 24, 25, 26, 27}
def C : Finset (ZMod 36) := {0, 4, 8}
def family : Finset (Finset (ZMod 36)) := {W0, W1}
def projection : ZMod 36 →+* ZMod 4 := ZMod.castHom (by decide) (ZMod 4)

theorem K_digit_description :
    K = (range 3 ×ˢ range 4).image (fun ij : ℕ × ℕ => ij.1 • (4 : ZMod 36) + ij.2 • 9) := by
  decide

theorem K_card : K.card = 12 := by decide

theorem family_parameters :
    Nat.Prime 3 ∧ Nat.Prime 2 ∧ (3 : ℕ) ≠ 2 ∧ 3 ^ 2 * 2 ^ 2 = (36 : ℕ) ∧
      0 < (12 : ℕ) ∧ 2 ^ 2 ∣ (12 : ℕ) ∧ 3 ∣ (12 : ℕ) ∧ W0 ≠ W1 ∧ family.card = 2 := by
  decide

private def gridPoint (u v : ZMod 36) (ij : ℕ × ℕ) : ZMod 36 :=
  ij.1 • u + ij.2 • v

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

/-- An injectively parametrized rectangular grid has a factored character
sum. A nontrivial character with the indicated period kills either factor. -/
private theorem orthogonal_grid (Λ W : Finset (ZMod 36)) (r s : ℕ) (u v : ZMod 36)
    (hgrid : W = (range r ×ˢ range s).image (gridPoint u v))
    (hcard : W.card = r * s)
    (hchar : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b →
      ((a - b) * u ≠ 0 ∧ r • ((a - b) * u) = 0) ∨
      ((a - b) * v ≠ 0 ∧ s • ((a - b) * v) = 0)) : OrthogonalOn Λ W := by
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
  orthogonal_grid K W0 4 3 3 12 (by decide) (by decide) (by decide)

theorem orthogonal_W1 : OrthogonalOn K W1 :=
  orthogonal_grid K W1 4 3 1 12 (by decide) (by decide) (by decide)

theorem family_hypotheses : ∀ W ∈ family, W.card = 12 ∧ OrthogonalOn K W := by
  intro W hW
  rcases mem_insert.mp hW with rfl | hW
  · exact ⟨by decide, orthogonal_W0⟩
  · rw [mem_singleton.mp hW]
    exact ⟨by decide, orthogonal_W1⟩

theorem fiber_cardinalities : ∀ r : ZMod 4,
    (W0.filter fun w => projection w = r).card = 3 ∧
    (W1.filter fun w => projection w = r).card = 3 := by decide

/-- The first set has the same three residues modulo nine in every fiber. In
the second set those residues shift by the representative of the fiber. -/
theorem projected_fibers : ∀ r : ZMod 4,
    let π : ZMod 36 →+* ZMod 9 := ZMod.castHom (by decide) (ZMod 9)
    let B : Finset (ZMod 9) := {0, 3, 6}
    (W0.filter fun w => projection w = r).image π = B ∧
    (W1.filter fun w => projection w = r).image π = B.image (fun x => (r.val : ZMod 9) + x) := by
  decide

theorem not_translates : ∀ t : ZMod 36, W0.image (fun w => t + w) ≠ W1 := by decide

theorem complement_projection : C.image projection = {0} := by decide

private theorem tiles_of_count_one (W B : Finset (ZMod 36))
    (h : ∀ x : ZMod 36, (univ.filter fun z : W × B => z.1.1 + z.2.1 = x).card = 1) :
    TilesWith W B :=
  fun x => (Fintype.existsUnique_iff_card_one _).mpr (h x)

theorem common_explicit_complement : TilesWith W0 C ∧ TilesWith W1 C :=
  ⟨tiles_of_count_one _ _ (by decide), tiles_of_count_one _ _ (by decide)⟩

theorem family_with_same_complement : ∀ W ∈ family, TilesWith W C := by
  intro W hW
  rcases mem_insert.mp hW with rfl | hW
  · exact common_explicit_complement.1
  · rw [mem_singleton.mp hW]
    exact common_explicit_complement.2

def intermediateSpectrum : Finset (ZMod 36) := {0, 1, 2, 3, 4, 5}
def intermediateTile : Finset (ZMod 36) := {0, 6, 12, 18, 24, 30}

theorem intermediate_spectral_pair :
    intermediateSpectrum.card = 6 ∧ intermediateTile.card = 6 ∧
    2 ∣ intermediateTile.card ∧ ¬ 4 ∣ intermediateTile.card ∧
    OrthogonalOn intermediateSpectrum intermediateTile :=
  ⟨by decide, by decide, by decide, by decide,
    orthogonal_grid intermediateSpectrum intermediateTile 6 1 6 0 (by decide) (by decide)
      (by decide)⟩

theorem intermediate_fibers :
    intermediateTile.image projection = {0, 2} ∧
    (intermediateTile.filter fun w => projection w = 0).card = 3 ∧
    (intermediateTile.filter fun w => projection w = 1).card = 0 ∧
    (intermediateTile.filter fun w => projection w = 2).card = 3 ∧
    (intermediateTile.filter fun w => projection w = 3).card = 0 := by decide

end FugledeSaturatedControls

#print axioms FugledeSaturatedControls.K
#print axioms FugledeSaturatedControls.W0
#print axioms FugledeSaturatedControls.W1
#print axioms FugledeSaturatedControls.C
#print axioms FugledeSaturatedControls.family
#print axioms FugledeSaturatedControls.projection
#print axioms FugledeSaturatedControls.K_digit_description
#print axioms FugledeSaturatedControls.K_card
#print axioms FugledeSaturatedControls.family_parameters
#print axioms FugledeSaturatedControls.orthogonal_W0
#print axioms FugledeSaturatedControls.orthogonal_W1
#print axioms FugledeSaturatedControls.family_hypotheses
#print axioms FugledeSaturatedControls.fiber_cardinalities
#print axioms FugledeSaturatedControls.projected_fibers
#print axioms FugledeSaturatedControls.not_translates
#print axioms FugledeSaturatedControls.complement_projection
#print axioms FugledeSaturatedControls.common_explicit_complement
#print axioms FugledeSaturatedControls.family_with_same_complement
#print axioms FugledeSaturatedControls.intermediateSpectrum
#print axioms FugledeSaturatedControls.intermediateTile
#print axioms FugledeSaturatedControls.intermediate_spectral_pair
#print axioms FugledeSaturatedControls.intermediate_fibers
