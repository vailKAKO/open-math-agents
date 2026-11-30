import Erdos101NativeRepair.ExactConsumer

/-! Check the endpoint from outside the proof's module and namespace. -/

example :
    OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.H2 →
      OMA.R_Erdos101_erdos_101_R37.H2 :=
  Erdos101NativeRepair.r37_H2_of_sparsity

example :
    OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.H2 →
      (type_of% @Erdos101.erdos_101) :=
  Erdos101NativeRepair.erdos101_of_remaining_sparsity

#print axioms Erdos101NativeRepair.erdos101_of_remaining_sparsity
