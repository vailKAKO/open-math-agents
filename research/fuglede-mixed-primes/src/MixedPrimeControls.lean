import FugledePrimePower

/-! Explicit spectral pairs, projected sets and exact tilings for the odd-prime descent. -/

namespace FugledeMixedControls

open Finset FugledePrimePower

def K : Finset (ZMod 24) := {0, 3, 12, 15}
def W0 : Finset (ZMod 24) := {0, 1, 4, 5}
def W1 : Finset (ZMod 24) := {8, 17, 20, 21}
def C : Finset (ZMod 24) := {0, 2, 8, 10, 16, 18}
def family : Finset (Finset (ZMod 24)) := {W0, W1}
def project : ZMod 24 →+* ZMod 8 := ZMod.castHom (show 8 ∣ 24 by decide) (ZMod 8)
def baseTile : Finset (ZMod 8) := {0, 1, 4, 5}
def baseComplement : Finset (ZMod 8) := {0, 2}

private theorem half_character : ZMod.stdAddChar (12 : ZMod 24) = -1 := by
  have ho : addOrderOf (12 : ZMod 24) = 2 :=
    (ZMod.addOrderOf_coe 12 (n := 24) (by decide)).trans (by decide)
  exact ((ho ▸ primitive_stdAddChar_at (12 : ZMod 24)) :
    IsPrimitiveRoot (ZMod.stdAddChar (12 : ZMod 24)) 2).eq_neg_one_of_two_right

private theorem differences :
    ∀ a ∈ K, ∀ b ∈ K, a ≠ b →
      (a - b) * 8 = 0 ∧ (a - b = 12 ∨ (a - b) * 4 = 12) := by
  intro a ha b hb hne
  simp only [K, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | decide

private theorem sum_W0 (k : ZMod 24) :
    characterSum W0 k = (1 + ZMod.stdAddChar k) * (1 + ZMod.stdAddChar (k * 4)) := by
  have h₅ : k * 5 = k + k * 4 := by ring
  simp (disch := decide) only [characterSum, W0, sum_insert, sum_singleton, mul_zero,
    mul_one, AddChar.map_zero_eq_one, h₅, AddChar.map_add_eq_mul]
  ring

private theorem sum_W1 (k : ZMod 24) (h₈ : k * 8 = 0) :
    characterSum W1 k = characterSum W0 k := by
  have h₁₇ : k * 17 = k := by linear_combination 2 * h₈
  have h₂₀ : k * 20 = k * 4 := by linear_combination 2 * h₈
  have h₂₁ : k * 21 = k * 5 := by linear_combination 2 * h₈
  simp (disch := decide) only [characterSum, W0, W1, sum_insert, sum_singleton, mul_zero,
    mul_one, h₈, h₁₇, h₂₀, h₂₁]

theorem orthogonal_W0 : OrthogonalOn K W0 := by
  intro a ha b hb hne
  simp only [literalPhase_eq_stdAddChar]
  change characterSum W0 (a - b) = 0
  rw [sum_W0]
  rcases (differences a ha b hb hne).2 with h | h <;> simp [h, half_character]

theorem orthogonal_W1 : OrthogonalOn K W1 := by
  intro a ha b hb hne
  simp only [literalPhase_eq_stdAddChar]
  change characterSum W1 (a - b) = 0
  rw [sum_W1 _ (differences a ha b hb hne).1]
  simpa only [literalPhase_eq_stdAddChar, characterSum] using orthogonal_W0 a ha b hb hne

theorem family_hypotheses :
    K.card = 4 ∧ W0 ≠ W1 ∧ family.card = 2 ∧
      ∀ W ∈ family, W.card = 4 ∧ OrthogonalOn K W := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro W hW
  simp only [family, mem_insert, mem_singleton] at hW
  rcases hW with rfl | rfl
  · exact ⟨by decide, orthogonal_W0⟩
  · exact ⟨by decide, orthogonal_W1⟩

theorem arithmetic_hypotheses :
    24 = 3 * 2 ^ 3 ∧ Nat.Prime 2 ∧ Nat.Prime 3 ∧ 3 ≤ 3 ∧
      Nat.Coprime 3 8 ∧ ¬3 ∣ K.card ∧ ¬3 ∣ W0.card ∧ ¬3 ∣ W1.card := by decide

theorem signed_wrap :
    literalPhase (0 : ZMod 24) 3 5 = ZMod.stdAddChar (9 : ZMod 24) := by
  rw [literalPhase_eq_stdAddChar]
  exact congrArg (ZMod.stdAddChar (N := 24)) (show ((0 : ZMod 24) - 3) * 5 = 9 by decide)

theorem projected_sets :
    W0.image project = baseTile ∧ W1.image project = baseTile ∧
      K.image project = {0, 3, 4, 7} := by decide

theorem projected_injections :
    Set.InjOn project (W0 : Set (ZMod 24)) ∧ Set.InjOn project (W1 : Set (ZMod 24)) ∧
      Set.InjOn project (K : Set (ZMod 24)) :=
  ⟨card_image_iff.mp (by decide), card_image_iff.mp (by decide), card_image_iff.mp (by decide)⟩

theorem full_preimage :
    C = Finset.univ.filter (fun x : ZMod 24 => project x ∈ baseComplement) := by decide

private theorem tiles_of_count_one {N : ℕ} (W C : Finset (ZMod N))
    (h : ∀ m : ZMod N, (Finset.univ.filter fun q : W × C => q.1.1 + q.2.1 = m).card = 1) :
    TilesWith W C :=
  fun m => (Fintype.existsUnique_iff_card_one _).mpr (h m)

theorem base_tiling : TilesWith baseTile baseComplement :=
  tiles_of_count_one _ _ (by decide)

theorem common_explicit_complement : TilesWith W0 C ∧ TilesWith W1 C :=
  ⟨tiles_of_count_one _ _ (by decide), tiles_of_count_one _ _ (by decide)⟩

theorem family_with_same_complement : ∀ W ∈ family, TilesWith W C := by
  intro W hW
  simp only [family, mem_insert, mem_singleton] at hW
  rcases hW with rfl | rfl
  · exact common_explicit_complement.1
  · exact common_explicit_complement.2

def divisibleTile : Finset (ZMod 12) := {0, 4, 8}
def divisibleSpectrum : Finset (ZMod 12) := {0, 1, 2}
def projectFour : ZMod 12 →+* ZMod 4 := ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4)

theorem divisible_orthogonal : OrthogonalOn divisibleSpectrum divisibleTile := by
  intro a ha b hb hne
  have ho : addOrderOf ((a - b) * 4) = 3 := by
    have hx (x : ZMod 12) : addOrderOf x = 12 / Nat.gcd 12 x.val := by
      simpa only [ZMod.natCast_zmod_val] using ZMod.addOrderOf_coe x.val (n := 12) (by decide)
    rw [hx]
    have d : ∀ u ∈ divisibleSpectrum, ∀ v ∈ divisibleSpectrum, u ≠ v →
        12 / Nat.gcd 12 (((u - v) * 4).val) = 3 := by
      simp only [divisibleSpectrum, forall_mem_insert, mem_singleton, forall_eq]
      decide
    exact d a ha b hb hne
  have hζ : IsPrimitiveRoot (ZMod.stdAddChar ((a - b) * 4)) 3 :=
    (congrArg (IsPrimitiveRoot (ZMod.stdAddChar ((a - b) * 4))) ho).mp
      (primitive_stdAddChar_at ((a - b) * 4))
  have h₈ : (a - b) * 8 = (a - b) * 4 + (a - b) * 4 := by ring
  simp (disch := decide) only [divisibleTile, sum_insert, sum_singleton, literalPhase_eq_stdAddChar,
    mul_zero, AddChar.map_zero_eq_one, h₈, AddChar.map_add_eq_mul]
  simpa only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, pow_two, add_assoc]
    using hζ.geom_sum_eq_zero (by decide)

/-- With the deleted prime dividing the spectral cardinality, physical projection can collapse. -/
theorem divisible_projection_collision :
    divisibleTile.card = 3 ∧ divisibleSpectrum.card = divisibleTile.card ∧ 3 ∣ divisibleTile.card ∧
      divisibleTile.image projectFour = {0} ∧ ¬ Set.InjOn projectFour (divisibleTile : Set _) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro hinj
  exact (show (0 : ZMod 12) ≠ 4 by decide)
    (hinj (show (0 : ZMod 12) ∈ divisibleTile by decide)
      (show (4 : ZMod 12) ∈ divisibleTile by decide) (by decide))

theorem divisible_tile_still_tiles : TilesWith divisibleTile {0, 1, 2, 3} :=
  tiles_of_count_one _ _ (by decide)

end FugledeMixedControls

#print axioms FugledeMixedControls.orthogonal_W0
#print axioms FugledeMixedControls.orthogonal_W1
#print axioms FugledeMixedControls.family_hypotheses
#print axioms FugledeMixedControls.arithmetic_hypotheses
#print axioms FugledeMixedControls.signed_wrap
#print axioms FugledeMixedControls.projected_sets
#print axioms FugledeMixedControls.projected_injections
#print axioms FugledeMixedControls.full_preimage
#print axioms FugledeMixedControls.base_tiling
#print axioms FugledeMixedControls.common_explicit_complement
#print axioms FugledeMixedControls.family_with_same_complement
#print axioms FugledeMixedControls.divisible_orthogonal
#print axioms FugledeMixedControls.divisible_projection_collision
#print axioms FugledeMixedControls.divisible_tile_still_tiles
