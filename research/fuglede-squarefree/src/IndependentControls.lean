import RegisteredConsumer

/-! Separate kernel-choice, family-vacuity and unrestricted-consumer boundary checks. -/

namespace FugledeSquarefreeIndependent
open FugledePrimePower FugledeSquarefree Finset

/-- One explicit witness survives independently varied spectra, with the witness binder first. -/
theorem witness_precedes_spectra {N m : ℕ} [NeZero N] (hs : Squarefree N) (hm : 0 < m) :
    ∃ C : Finset (ZMod N), C = canonicalComplement N m ∧
      ∀ K : Finset (ZMod N), ∀ W : Finset (ZMod N),
        K.card = m → W.card = m → OrthogonalOn K W → TilesWith W C :=
  ⟨_, rfl, fun K W hK hW ho => canonical_tiles hs hm W K hW hK ho⟩

/-- A native spectrum of a nondividing size can be supplied, but its eligible family must be empty. -/
theorem nondividing_forces_empty {N m : ℕ} [NeZero N] (hs : Squarefree N) (hm : 0 < m)
    (K : Finset (ZMod N)) (family : Finset (Finset (ZMod N))) (hK : K.card = m)
    (hF : ∀ W ∈ family, W.card = m ∧ OrthogonalOn K W) (hnd : ¬ m ∣ N) :
    family = ∅ ∧ canonicalComplement N m = ∅ := by
  refine ⟨Finset.eq_empty_iff_forall_notMem.mpr ?_, dif_neg hnd⟩
  intro W hW
  obtain ⟨hw, ho⟩ := hF W hW
  have hpos : 0 < W.card := hw.symm ▸ hm
  have hsp := (FugledeMixedPrime.spectralPair_matches W K).2
    ⟨Finset.card_pos.mp hpos, hw.trans hK.symm, ho⟩
  obtain ⟨hd, _⟩ := spectral_transversal hs hm W K hw hsp
  exact hnd hd

theorem residual_common :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H2 ↔
      ∀ (N : ℕ) (_ : NeZero N), ¬Squarefree N → CommonAt N := by
  rw [FugledeSquarefreeConsumer.exact_H2]
  constructor
  · exact fun h N nz _ => h N nz
  · intro h N nz
    by_cases hs : Squarefree N
    · exact @squarefree_common N nz hs
    · exact h N nz hs

theorem residual_individual :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1.H1 ↔
      ∀ (N : ℕ) (_ : NeZero N), ¬Squarefree N → IndividualAt N := by
  rw [FugledeSquarefreeConsumer.exact_H1]
  constructor
  · exact fun h N nz _ => h N nz
  · intro h N nz
    by_cases hs : Squarefree N
    · exact @squarefree_individual N nz hs
    · exact h N nz hs

/-- Removing unused factors in either order, then taking the parity endpoint, gives exactly x mod 3. -/
theorem literal_quotient_diamond (x : ZMod 210) :
    let left : ZMod 210 →+* ZMod 3 :=
      (ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)).comp
        ((ZMod.castHom (show 6 ∣ 42 by decide) (ZMod 6)).comp
          (ZMod.castHom (show 42 ∣ 210 by decide) (ZMod 42)))
    let right : ZMod 210 →+* ZMod 3 :=
      (ZMod.castHom (show 3 ∣ 6 by decide) (ZMod 3)).comp
        ((ZMod.castHom (show 6 ∣ 30 by decide) (ZMod 6)).comp
          (ZMod.castHom (show 30 ∣ 210 by decide) (ZMod 30)))
    left x = ZMod.castHom (show 3 ∣ 210 by decide) (ZMod 3) x ∧
      right x = ZMod.castHom (show 3 ∣ 210 by decide) (ZMod 3) x := by
  simp only [ZMod.castHom_comp, and_self]

/-- Interchanging the prescribed cardinality with its cofactor changes the canonical complement. -/
theorem quotient_size_is_cardinality :
    (3 : ZMod 210) ∈ canonicalComplement 210 3 ∧
      (3 : ZMod 210) ∉ canonicalComplement 210 70 := by
  decide

end FugledeSquarefreeIndependent

#print axioms FugledeSquarefreeIndependent.witness_precedes_spectra
#print axioms FugledeSquarefreeIndependent.nondividing_forces_empty
#print axioms FugledeSquarefreeIndependent.residual_common
#print axioms FugledeSquarefreeIndependent.residual_individual
#print axioms FugledeSquarefreeIndependent.literal_quotient_diamond
#print axioms FugledeSquarefreeIndependent.quotient_size_is_cardinality
