import CasasAlveroGoodQuintic
import RegisteredH1

/-! Conditional composition with the actual registered small-degree solution and reducer. -/

open Polynomial CasasAlvero CasasAlveroQuintic

namespace QuinticReview

theorem nativeFromComplement
    (remaining : ∀ {K : Type} [Field K] [CharZero K] (P : K[X]),
      P.Monic → 4 ≤ P.natDegree → ¬ GoodQuinticDegree P.natDegree →
      HasCasasAlveroProp P → ∃ a : K, P = (X - C a) ^ P.natDegree) :
    type_of% @CasasAlvero.casas_alvero_conjecture :=
  OMA.R_CasasAlvero_casas_alvero_conjecture_R2.main OMA.solution
    (large_degree_from_complement remaining)

theorem degreeSixtyFive {K : Type*} [Field K] [CharZero K] (P : K[X])
    (hm : P.Monic) (hd : P.natDegree = 65) (hc : HasCasasAlveroProp P) :
    ∃ a : K, P = (X - C a) ^ P.natDegree :=
  five_mul_prime_power 13 1 (by decide) (by decide) P hm hd hc

theorem primeFiveFamily {K : Type*} [Field K] [CharZero K] (k : ℕ) (P : K[X])
    (hm : P.Monic) (hd : P.natDegree = 5 * 5^k) (hc : HasCasasAlveroProp P) :
    ∃ a : K, P = (X - C a) ^ P.natDegree :=
  five_mul_prime_power 5 k (by decide) (by decide) P hm hd hc

theorem exponentZero : GoodQuinticDegree 5 :=
  ⟨5, 0, by decide, by decide, by decide⟩

theorem degreeTenInComplement : ¬ GoodQuinticDegree 10 := by
  rintro ⟨p, k, hp, hgood, hten⟩
  have heq : p ^ k = 2 := by omega
  have hk : k ≠ 0 := by rintro rfl; simp at heq
  have hdvd : p ∣ 2 := heq ▸ dvd_pow_self p hk
  have htwo := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
  exact hgood (htwo ▸ (by decide : 2 ∈ exceptionalPrimes))

#print axioms OMA.solution
#print axioms OMA.R_CasasAlvero_casas_alvero_conjecture_R2.main
#print axioms nativeFromComplement
#print axioms degreeSixtyFive
#print axioms primeFiveFamily
#print axioms exponentZero
#print axioms degreeTenInComplement

end QuinticReview
