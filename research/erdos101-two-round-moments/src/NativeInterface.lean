import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1

/-! The exact merged consumer with its two finite and asymptotic premises. -/

namespace Erdos101TwoRoundProbe

theorem native_consumer
    (extract : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1.H1)
    (sparse : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1.H2) :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1.H2 :=
  OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1.main extract sparse

#print axioms Erdos101TwoRoundProbe.native_consumer
end Erdos101TwoRoundProbe
