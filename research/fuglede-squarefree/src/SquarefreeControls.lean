import FugledePrimePower

/-! Two explicit common-spectrum families in the square-free cyclic groups of orders 30 and 6. -/

namespace FugledeSquarefreeControls

open Finset FugledePrimePower

/-- An `m`-torsion frequency set is orthogonal on any complete system of residues modulo `m`.
The two hypotheses on the physical points make the sum over representatives a geometric sum. -/
theorem orthogonal_of_complete_residues {N m : ℕ} [NeZero N] (K W : Finset (ZMod N))
    (hK : ∀ a ∈ K, m • a = 0) (hcard : W.card = m)
    (hresidues : W.image (fun w => w.val % m) = range m) : OrthogonalOn K W := by
  have hinj : Set.InjOn (fun w : ZMod N => w.val % m) (W : Set (ZMod N)) :=
    card_image_iff.mp (by rw [hresidues, card_range, hcard])
  intro a ha b hb hab
  have hpow : ZMod.stdAddChar (a - b) ^ m = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_sub, hK a ha, hK b hb, sub_self,
      AddChar.map_zero_eq_one]
  have hne : ZMod.stdAddChar (a - b) ≠ 1 := by
    intro he
    apply hab
    apply sub_eq_zero.mp
    apply ZMod.injective_stdAddChar
    rwa [AddChar.map_zero_eq_one]
  calc
    _ = ∑ w ∈ W, ZMod.stdAddChar (a - b) ^ (w.val % m) := by
      refine sum_congr rfl fun w _ => ?_
      rw [literalPhase_eq_stdAddChar, ← pow_eq_pow_mod w.val hpow, ← AddChar.map_nsmul_eq_pow,
        nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
    _ = ∑ j ∈ range m, ZMod.stdAddChar (a - b) ^ j := by
      rw [← hresidues, sum_image hinj]
    _ = 0 := by
      have h := geom_sum_mul (ZMod.stdAddChar (a - b)) m
      rw [hpow, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)

private theorem tiles_of_count_one {N : ℕ} (W C : Finset (ZMod N))
    (h : ∀ x : ZMod N, (univ.filter fun q : W × C => q.1.1 + q.2.1 = x).card = 1) :
    TilesWith W C :=
  fun x => (Fintype.existsUnique_iff_card_one _).mpr (h x)

private theorem squarefree_six : Squarefree (6 : ℕ) :=
  (Nat.squarefree_mul (show Nat.Coprime 2 3 by decide)).2
    ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

namespace Thirty

def K : Finset (ZMod 30) := {0, 5, 10, 15, 20, 25}
def W0 : Finset (ZMod 30) := {0, 1, 2, 3, 4, 5}
def W1 : Finset (ZMod 30) := {4, 6, 11, 13, 20, 27}
def C : Finset (ZMod 30) := {0, 6, 12, 18, 24}
def family : Finset (Finset (ZMod 30)) := {W0, W1}
def reduction : ZMod 30 →+* ZMod 6 := ZMod.castHom (by decide) (ZMod 6)

theorem arithmetic_hypotheses :
    Squarefree (30 : ℕ) ∧ 0 < K.card ∧ 2 ∣ K.card ∧ 3 ∣ K.card ∧ ¬5 ∣ K.card :=
  ⟨(Nat.squarefree_mul (show Nat.Coprime 6 5 by decide)).2
    ⟨squarefree_six, (show Nat.Prime 5 by decide).squarefree⟩, by decide⟩

theorem orthogonal_W0 : OrthogonalOn K W0 :=
  orthogonal_of_complete_residues (m := 6) K W0 (by decide) (by decide) (by decide)

theorem orthogonal_W1 : OrthogonalOn K W1 :=
  orthogonal_of_complete_residues (m := 6) K W1 (by decide) (by decide) (by decide)

theorem family_hypotheses :
    K.card = 6 ∧ W0 ≠ W1 ∧ family.card = 2 ∧
      ∀ W ∈ family, W.card = 6 ∧ OrthogonalOn K W := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro W hW
  rcases mem_insert.mp hW with rfl | hW
  · exact ⟨by decide, orthogonal_W0⟩
  · rw [mem_singleton.mp hW]
    exact ⟨by decide, orthogonal_W1⟩

theorem complement_eq_kernel :
    C = univ.filter (fun x : ZMod 30 => reduction x = 0) := by decide

theorem physical_reductions :
    W0.image reduction = univ ∧ W1.image reduction = univ ∧
      Set.InjOn reduction (W0 : Set (ZMod 30)) ∧ Set.InjOn reduction (W1 : Set (ZMod 30)) :=
  ⟨by decide, by decide, card_image_iff.mp (by decide), card_image_iff.mp (by decide)⟩

theorem common_explicit_complement : TilesWith W0 C ∧ TilesWith W1 C :=
  ⟨tiles_of_count_one _ _ (by decide), tiles_of_count_one _ _ (by decide)⟩

theorem family_with_same_complement : ∀ W ∈ family, TilesWith W C := by
  intro W hW
  rcases mem_insert.mp hW with rfl | hW
  · exact common_explicit_complement.1
  · rw [mem_singleton.mp hW]
    exact common_explicit_complement.2

end Thirty

namespace Six

def K : Finset (ZMod 6) := {0, 2, 4}
def W0 : Finset (ZMod 6) := {0, 1, 2}
def W1 : Finset (ZMod 6) := {1, 3, 5}
def C : Finset (ZMod 6) := {0, 3}
def family : Finset (Finset (ZMod 6)) := {W0, W1}
def reduction : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide) (ZMod 3)

theorem arithmetic_hypotheses :
    Squarefree (6 : ℕ) ∧ 0 < K.card ∧ 6 = 2 * K.card ∧ ¬2 ∣ K.card :=
  ⟨squarefree_six, by decide⟩

theorem orthogonal_W0 : OrthogonalOn K W0 :=
  orthogonal_of_complete_residues (m := 3) K W0 (by decide) (by decide) (by decide)

theorem orthogonal_W1 : OrthogonalOn K W1 :=
  orthogonal_of_complete_residues (m := 3) K W1 (by decide) (by decide) (by decide)

theorem family_hypotheses :
    K.card = 3 ∧ W0 ≠ W1 ∧ family.card = 2 ∧
      ∀ W ∈ family, W.card = 3 ∧ OrthogonalOn K W := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro W hW
  rcases mem_insert.mp hW with rfl | hW
  · exact ⟨by decide, orthogonal_W0⟩
  · rw [mem_singleton.mp hW]
    exact ⟨by decide, orthogonal_W1⟩

theorem complement_eq_kernel :
    C = univ.filter (fun x : ZMod 6 => reduction x = 0) := by decide

theorem physical_reductions :
    W0.image reduction = univ ∧ W1.image reduction = univ ∧
      Set.InjOn reduction (W0 : Set (ZMod 6)) ∧ Set.InjOn reduction (W1 : Set (ZMod 6)) :=
  ⟨by decide, by decide, card_image_iff.mp (by decide), card_image_iff.mp (by decide)⟩

theorem common_explicit_complement : TilesWith W0 C ∧ TilesWith W1 C :=
  ⟨tiles_of_count_one _ _ (by decide), tiles_of_count_one _ _ (by decide)⟩

theorem family_with_same_complement : ∀ W ∈ family, TilesWith W C := by
  intro W hW
  rcases mem_insert.mp hW with rfl | hW
  · exact common_explicit_complement.1
  · rw [mem_singleton.mp hW]
    exact common_explicit_complement.2

end Six

end FugledeSquarefreeControls

#print axioms FugledeSquarefreeControls.orthogonal_of_complete_residues
#print axioms FugledeSquarefreeControls.Thirty.arithmetic_hypotheses
#print axioms FugledeSquarefreeControls.Thirty.orthogonal_W0
#print axioms FugledeSquarefreeControls.Thirty.orthogonal_W1
#print axioms FugledeSquarefreeControls.Thirty.family_hypotheses
#print axioms FugledeSquarefreeControls.Thirty.complement_eq_kernel
#print axioms FugledeSquarefreeControls.Thirty.physical_reductions
#print axioms FugledeSquarefreeControls.Thirty.common_explicit_complement
#print axioms FugledeSquarefreeControls.Thirty.family_with_same_complement
#print axioms FugledeSquarefreeControls.Six.arithmetic_hypotheses
#print axioms FugledeSquarefreeControls.Six.orthogonal_W0
#print axioms FugledeSquarefreeControls.Six.orthogonal_W1
#print axioms FugledeSquarefreeControls.Six.family_hypotheses
#print axioms FugledeSquarefreeControls.Six.complement_eq_kernel
#print axioms FugledeSquarefreeControls.Six.physical_reductions
#print axioms FugledeSquarefreeControls.Six.common_explicit_complement
#print axioms FugledeSquarefreeControls.Six.family_with_same_complement
