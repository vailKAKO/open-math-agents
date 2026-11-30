import SerreDimExact

/-! Check the literal Serre leaf and its actual merged parent application. -/

open IsLocalRing
open scoped TensorProduct

set_option autoImplicit false

namespace SerreDimensionReview

theorem literal_H1 :
    _root_.OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1.H1 ↔
      ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
        (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
        IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
        ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) ≤ ringKrullDim S :=
  Iff.rfl

theorem actual_parent (strict_vanishing : _root_.OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1.H2) :
    _root_.OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1.H3 :=
  _root_.OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1.main _root_.OMA.solution strict_vanishing

end SerreDimensionReview

#print axioms OMA.solution
#print axioms SerreAccepted.h2
#print axioms SerreAccepted.h3
#print axioms SerreAccepted.h4
#print axioms SerreCompleteDimension.exact_of_accepted_obligations
#print axioms SerreDimensionReview.literal_H1
#print axioms SerreDimensionReview.actual_parent
#print axioms OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1.main
#print axioms OMA.R_SerreMultiplicityConjectures_supportDim_add_supportDim_le_ringKrullDim_R1.prime_dim_ineq_of_complete
#print axioms OMA.R_SerreMultiplicityConjectures_supportDim_add_supportDim_le_ringKrullDim_R1.support_subset_closedPoint_of_isFiniteLength
#print axioms OMA.R_SerreMultiplicityConjectures_supportDim_add_supportDim_le_ringKrullDim_R1.mem_support_tensorProduct_of_mem
