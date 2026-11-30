import NativeAxiomProbe
import NativeConsumers

/-! Application to the registered statement in the proof-dependent frozen source. -/

open Filter

namespace Review961Diagnostic

theorem original_ub : type_of% @Erdos961.erdos_961.variants.erdos_upper_bound := by
  apply Erdos961GapProbe.flooredConsumer Review961.literalFloor
  filter_upwards [Erdos961Gap.blockLength_bounds] with k hk
  exact hk.2.2.2.2

#print axioms Erdos961.erdos_961.sylvester_schur
#print axioms Erdos961.erdos_961.variants.well_defined
#print axioms Erdos961GapProbe.f_reflexive
#print axioms original_ub

end Review961Diagnostic
