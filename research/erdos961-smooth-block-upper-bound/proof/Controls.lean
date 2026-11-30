import ExactPredicate

/-! Boundary controls for the native interval and multiplier convention. -/

open Finset

namespace Erdos961GapControls

open Erdos961Gap

theorem right_endpoint_is_included : HasLargeFactor 10 20 2 := by
  exact hasLargeFactor_of_multiple (d := 2) (p := 11) (by decide) (by decide) (by decide) (by decide)

theorem equal_prime_does_not_qualify : ¬ HasLargeFactor 7 13 1 := by
  rintro ⟨n, hn, p, hp, hkp, hdiv⟩
  obtain ⟨hl, hr⟩ := mem_Ioc.mp hn
  have hn14 : n = 14 := by omega
  subst n
  have hd : p ∣ 2 * 7 := hdiv
  rcases hp.dvd_mul.mp hd with htwo | hseven
  · exact (not_lt_of_ge ((Nat.le_of_dvd (by decide : 0 < 2) htwo).trans (by decide))) hkp
  · exact (not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < 7) hseven)) hkp

theorem shared_prime_multiplier :
    7 ∈ divisorIndices 11 47 2 ∧ 7 ∈ (Ioc (47 / 7) ((47 + 2) / 7)).filter Nat.Prime ∧
      7 ∣ (49 : ℕ).choose 2 ∧ ¬ Nat.Coprime 7 7 := by
  decide

theorem small_prime_addback :
    #((Ioc 1 3).filter Nat.Prime) = 2 ∧ #((Ioc 1 3).filter (Nat.Coprime (primorial 3))) = 0 := by
  decide

#print axioms right_endpoint_is_included
#print axioms equal_prime_does_not_qualify
#print axioms shared_prime_multiplier
#print axioms small_prime_addback

end Erdos961GapControls
