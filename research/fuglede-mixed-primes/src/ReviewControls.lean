import MixedPrimeFuglede

/-! Independent size-dependent consumer remainders and a true spectral pair for which an excluded projection fails. -/

namespace FugledeMixedBoundary
open FugledeMixedPrime FugledePrimePower Finset

def Covered (N size : Nat) : Prop :=
  ∃ (p n : Nat) (qs : List Nat), p.Prime ∧ qs.Nodup ∧
    (∀ q ∈ qs, q.Prime ∧ 3 ≤ q ∧ q ≠ p ∧ ¬ q ∣ size) ∧ N = qs.prod * p^n

theorem common_remainder :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H2 ↔
      ∀ N, NeZero N → ∀ m, 0 < m → ¬ Covered N m → CommonFamilyAtSize N m := by
  rw [registered_commonAtSize]
  constructor
  · exact fun all N nz m hm _ => all N nz m hm
  · intro other N nz m hm
    by_cases hs : Covered N m
    · obtain ⟨p,n,qs,hp,hd,hq,rfl⟩ := hs
      exact commonFamily_mixedPrimes p n m hp hm qs hd hq
    · exact other N nz m hm hs

theorem individual_remainder :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1.H1 ↔
      ∀ N, NeZero N → ∀ W K : Finset (ZMod N), 0 < W.card → K.card = W.card →
        OrthogonalOn K W → ¬ Covered N W.card → ∃ C, TilesWith W C := by
  rw [individual_registration]
  constructor
  · exact fun all N nz W K pos card orth _ => all N nz W K pos card orth
  · intro other N nz W K pos card orth
    by_cases hs : Covered N W.card
    · obtain ⟨p,n,qs,hp,hd,hq,rfl⟩ := hs
      exact individual_mixedPrimes p n hp qs hd W K pos card orth hq
    · exact other N nz W K pos card orth hs

theorem common_parent
    (rational : OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H1)
    (outside : ∀ N, NeZero N → ∀ m, 0 < m → ¬ Covered N m → CommonFamilyAtSize N m) :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1.H4 :=
  OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.main rational (common_remainder.mpr outside)

theorem individual_parent
    (lifting : OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1.H2)
    (outside : ∀ N, NeZero N → ∀ W K : Finset (ZMod N), 0 < W.card → K.card = W.card →
      OrthogonalOn K W → ¬ Covered N W.card → ∃ C, TilesWith W C) :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H2 :=
  OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1.main (individual_remainder.mpr outside) lifting

theorem size_matters_at_six : Covered 6 2 ∧ ¬ Covered 6 3 := by
  constructor
  · refine ⟨2,1,[3],by decide,by decide,?_,by decide⟩
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    decide
  · rintro ⟨p,n,qs,hp,_,hcond,he⟩
    cases qs with
    | nil =>
      simp only [List.prod_nil,one_mul] at he
      have h2 : 2 ∣ p^n := by rw [← he]; decide
      have h3 : 3 ∣ p^n := by rw [← he]; decide
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h2)
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow h3)
      omega
    | cons q qs =>
      obtain ⟨hq,hodd,_,hnd⟩ := hcond q (by simp)
      have hd : q ∣ 6 := by rw [he,List.prod_cons,mul_assoc]; exact dvd_mul_right _ _
      have hupper := Nat.le_of_dvd (by decide : 0 < 6) hd
      interval_cases q <;> norm_num at *

def W : Finset (ZMod 6) := {0,2,4}
def K : Finset (ZMod 6) := {0,1,2}

private theorem order_three {a b : ZMod 6} (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) :
    addOrderOf ((a-b)*2) = 3 := by
  have hh : (a-b)*2 = 2 ∨ (a-b)*2 = 4 := by
    simp only [K,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hab rfl).elim | decide
  rcases hh with h | h
  · rw [h]; exact (ZMod.addOrderOf_coe 2 (n:=6) (by decide)).trans (by decide)
  · rw [h]; exact (ZMod.addOrderOf_coe 4 (n:=6) (by decide)).trans (by decide)

theorem spectral_with_dividing_cardinality :
    FugledeAudit.IsCyclicSpectralPair W K ∧ 3 ∣ W.card := by
  refine ⟨(spectralPair_matches W K).2 ⟨by decide,by decide,?_⟩,by decide⟩
  intro a ha b hb hab
  let k := a - b
  let z := ZMod.stdAddChar (k*2)
  have horder : addOrderOf (k*2) = 3 := order_three ha hb hab
  have hprim : IsPrimitiveRoot z 3 := horder ▸ primitive_stdAddChar_at (k*2)
  have hzero := hprim.geom_sum_eq_zero (by decide : 1 < 3)
  have h4 : k*4 = k*2+k*2 := by ring
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one] at hzero
  simp only [literalPhase_eq_stdAddChar]
  change characterSum W k = 0
  simp (disch := decide) only [characterSum,W,sum_insert,sum_singleton,mul_zero,
    AddChar.map_zero_eq_one,h4,AddChar.map_add_eq_mul]
  change 1 + (z + z*z) = 0
  linear_combination hzero

theorem physical_projection_fails : ¬ Set.InjOn (FugledeAudit.reducePrimeFactor 3 2) (W : Set (ZMod 6)) := by
  intro hinj
  let π := FugledeAudit.reducePrimeFactor 3 2
  have he : π (0 : ZMod 6) = π 2 :=
    (map_zero π).trans ((map_natCast π 2).trans (ZMod.natCast_self 2)).symm
  exact (by decide : (0 : ZMod 6) ≠ 2) (hinj (by decide) (by decide) he)

theorem signed_orientation :
    literalPhase (1 : ZMod 6) 5 2 = ZMod.stdAddChar (4 : ZMod 6) ∧
    literalPhase (1 : ZMod 6) 5 2 ≠ literalPhase (5 : ZMod 6) 1 2 ∧
    literalPhase (1 : ZMod 6) 5 2 ≠ ZMod.stdAddChar (0 : ZMod 6) := by
  simp only [literalPhase_eq_stdAddChar]
  refine ⟨congrArg (ZMod.stdAddChar (N:=6)) (by decide),?_,?_⟩
  · exact fun he => (by decide : ((1 : ZMod 6)-5)*2 ≠ (5-1)*2) (ZMod.injective_stdAddChar he)
  · exact fun he => (by decide : ((1 : ZMod 6)-5)*2 ≠ 0) (ZMod.injective_stdAddChar he)

#print axioms common_remainder
#print axioms individual_remainder
#print axioms common_parent
#print axioms individual_parent
#print axioms size_matters_at_six
#print axioms spectral_with_dividing_cardinality
#print axioms physical_projection_fails
#print axioms signed_orientation
end FugledeMixedBoundary
