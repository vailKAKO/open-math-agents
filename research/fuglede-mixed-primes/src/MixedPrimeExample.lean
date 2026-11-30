import MixedPrimeFuglede
import MixedPrimeControls

/-! Apply the actual mixed-prime consumer to a nonempty two-set family. -/

namespace FugledeMixedPrimeReview

open FugledeMixedPrime FugledePrimePower FugledeMixedControls

theorem actual_modulus_24_projection :
    FugledeAudit.reducePrimeFactor 3 8 = project := rfl

theorem actual_modulus_24_consumer :
    ∃ T : Finset (ZMod 24), ∀ W ∈ family, TilesWith W T := by
  apply commonFamily_mixedPrimes 2 3 4 Nat.prime_two (by decide) [3] (by decide)
    (fun q hq => by
      obtain rfl := List.mem_singleton.mp hq
      decide) K family
  · exact family_hypotheses.1
  · exact family_hypotheses.2.2.2

end FugledeMixedPrimeReview

#print axioms FugledeMixedPrimeReview.actual_modulus_24_projection
#print axioms FugledeMixedPrimeReview.actual_modulus_24_consumer
