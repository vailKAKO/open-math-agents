import NativeConsumers
import ReviewKernel

/-! Enumerate every clean candidate and review-consumer kernel declaration. -/

set_option maxHeartbeats 0 in
run_cmd do
  ReviewKernel.kernelCensus
    #[`QuantTheta, `Block, `Near, `Far, `SieveWeights, `SieveMass, `Interval, `IntervalAsymptotic,
      `IntermediateCount, `Intermediate, `ExactPredicate, `Controls, `NativeConsumers]
    #[`Erdos961Gap.native_smooth_block_bound, `Erdos961Gap.native_exists_short_block,
      `Erdos961Gap.minimalLength_lt_three, `Review961.literalFloor, `Review961.thresholdBeforeEndpoint,
      `Review961.attainedMinimum, `Review961.sieveThresholdBeforeLocation, `Review961.allWindowThresholds]
    "../../evidence/clean-census.json"
