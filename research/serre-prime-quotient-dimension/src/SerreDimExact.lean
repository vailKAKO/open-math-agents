import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1
import SerreBridge
import SerreAcceptedH2
import SerreAcceptedH3
import SerreAcceptedH4

/-! # Serre's dimension inequality for the complete prime quotients

This exact imported leaf uses the accepted dimension-inequality proof by
@ItsNotTheGabs with contributions by @mattdorman, @physbuzz, @marcusbuffett
and @skhakim. The local replay stages the accepted source of each used
hypothesis, with only the endpoint name changed to avoid collisions.
-/

theorem OMA.solution : OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1.H1 :=
  SerreCompleteDimension.exact_of_accepted_obligations
    SerreAccepted.h2 SerreAccepted.h3 SerreAccepted.h4
