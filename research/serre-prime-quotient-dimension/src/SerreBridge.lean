import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1
import OMAReductions.R_SerreMultiplicityConjectures_supportDim_add_supportDim_le_ringKrullDim_R1

/-! Finite-length tensor products supply the radical hypothesis for the merged
complete-ring dimension inequality, and the result has the registered leaf type. -/

open IsLocalRing
open scoped TensorProduct

namespace SerreCompleteDimension

open OMA.R_SerreMultiplicityConjectures_supportDim_add_supportDim_le_ringKrullDim_R1

private theorem radical_sup_of_finiteLength {S : Type} [CommRing S]
    [IsRegularLocalRing S] (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hfin : IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q))) :
    (P ⊔ Q).radical = maximalIdeal S := by
  apply le_antisymm
  · rw [← Ideal.IsPrime.radical (maximalIdeal.isMaximal S).isPrime]
    exact Ideal.radical_mono (sup_le (le_maximalIdeal (inferInstance : P.IsPrime).ne_top)
      (le_maximalIdeal (inferInstance : Q.IsPrime).ne_top))
  · rw [Ideal.radical_eq_sInf, le_sInf_iff]
    intro r ⟨hr, hprime⟩
    let x : PrimeSpectrum S := ⟨r, hprime⟩
    have hP : x ∈ Module.support S (S ⧸ P) := by
      rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
      exact le_sup_left.trans hr
    have hQ : x ∈ Module.support S (S ⧸ Q) := by
      rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
      exact le_sup_right.trans hr
    have hTensor := mem_support_tensorProduct_of_mem hP hQ
    have hx : x = closedPoint S := support_subset_closedPoint_of_isFiniteLength hfin hTensor
    exact (congrArg PrimeSpectrum.asIdeal hx).ge

/-- Specialize the accepted complete-ring dimension theorem to the native leaf. -/
theorem exact_of_accepted_obligations (h2 : H2) (h3 : H3) (h4 : H4) :
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1.H1 := by
  intro S _ _ _ P Q _ _ hfin
  exact prime_dim_ineq_of_complete h2 h3 h4 S P Q (radical_sup_of_finiteLength P Q hfin)

end SerreCompleteDimension
