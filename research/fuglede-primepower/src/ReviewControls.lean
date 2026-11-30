import FugledePrimePower

/-! Independently distinguish the two registered remainders and test odd-prime incidence and signs. -/

namespace FugledeRootReview
open FugledePrimePower Finset

def PrimePowerModulus (N : Nat) : Prop := ∃ p n : Nat, p.Prime ∧ N = p ^ n

theorem remainingCommon :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H2 ↔
      ∀ N, NeZero N → ¬ PrimePowerModulus N → CommonAt N := by
  rw [common_registration]
  constructor
  · exact fun h N nz _ => h N nz
  · intro other N nz
    by_cases hp : PrimePowerModulus N
    · obtain ⟨p,n,prime,rfl⟩ := hp
      exact commonAt_primePow p n prime
    · exact other N nz hp

theorem remainingIndividual :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1.H1 ↔
      ∀ N, NeZero N → ¬ PrimePowerModulus N → IndividualAt N := by
  rw [individual_registration]
  constructor
  · exact fun h N nz _ => h N nz
  · intro other N nz
    by_cases hp : PrimePowerModulus N
    · obtain ⟨p,n,prime,rfl⟩ := hp
      exact individualAt_primePow p n prime
    · exact other N nz hp

theorem commonParent (rational : OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H1)
    (mixed : ∀ N, NeZero N → ¬ PrimePowerModulus N → CommonAt N) :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1.H4 :=
  OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.main rational (remainingCommon.mpr mixed)

theorem individualParent
    (lift : OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1.H2)
    (mixed : ∀ N, NeZero N → ¬ PrimePowerModulus N → IndividualAt N) :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H2 :=
  OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1.main (remainingIndividual.mpr mixed) lift

theorem sixStillInRemainder : ¬ PrimePowerModulus 6 := by
  rintro ⟨p,n,hp,he⟩
  have h2 : 2 ∣ p^n := by rw [← he]; decide
  have h3 : 3 ∣ p^n := by rw [← he]; decide
  have h2p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h2)
  have h3p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow h3)
  omega

theorem emptySpectrumCard (p n : Nat) (hp : p.Prime) :
    ∃ C : Finset (ZMod (p ^ n)), C.card = p ^ n := by
  classical
  obtain ⟨C,hC,_,_⟩ := exists_complement_primePow p n hp ∅
  exact ⟨C, by simpa [positions] using hC⟩

theorem signedOdd :
    literalPhase (1 : ZMod 9) 6 2 = ZMod.stdAddChar (8 : ZMod 9) ∧
    literalPhase (1 : ZMod 9) 6 2 ≠ literalPhase (6 : ZMod 9) 1 2 ∧
    literalPhase (1 : ZMod 9) 6 2 ≠ ZMod.stdAddChar (0 : ZMod 9) := by
  simp only [literalPhase_eq_stdAddChar]
  refine ⟨congrArg (ZMod.stdAddChar (N := 9)) (by decide), ?_, ?_⟩
  · exact fun h => (by decide : ((1 : ZMod 9) - 6) * 2 ≠ (6 - 1) * 2) (ZMod.injective_stdAddChar h)
  · exact fun h => (by decide : ((1 : ZMod 9) - 6) * 2 ≠ 0) (ZMod.injective_stdAddChar h)

def W1 : Finset (ZMod 9) := {0,1,2}
def W2 : Finset (ZMod 9) := {0,1,5}
def C : Finset (ZMod 9) := {0,3,6}

theorem nontranslates : ¬∃ t : ZMod 9, W1.image (fun x => x+t) = W2 := by decide

private theorem tiles_by_count (A B : Finset (ZMod 9))
    (h : ∀ m, (univ.filter (fun q : A × B => q.1.1 + q.2.1 = m)).card = 1) :
    TilesWith A B := fun m => (Fintype.existsUnique_iff_card_one _).2 (h m)

theorem sharedOdd : TilesWith W1 C ∧ TilesWith W2 C :=
  ⟨tiles_by_count _ _ (by decide), tiles_by_count _ _ (by decide)⟩

theorem swappedDigitsFail : ¬ TilesWith W2 W1 := by
  intro h
  have cnt := (Fintype.existsUnique_iff_card_one _).1 (h 1)
  exact (by decide : (univ.filter (fun q : W2 × W1 => q.1.1 + q.2.1 = 1)).card ≠ 1) cnt

#print axioms remainingCommon
#print axioms remainingIndividual
#print axioms commonParent
#print axioms individualParent
#print axioms sixStillInRemainder
#print axioms emptySpectrumCard
#print axioms signedOdd
#print axioms nontranslates
#print axioms sharedOdd
#print axioms swappedDigitsFail
end FugledeRootReview
