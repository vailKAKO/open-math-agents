import HMYDonor
import Erdos60Packing

/-! Definitional comparison with the independently compiled He–Ma–Yang graph. -/

namespace PackingReview

theorem samePolarity (K : Type*) [Field K] : Unit11.Polarity.P K = HMY.polG K := rfl

theorem donorGraphAfterDeletion (K : Type*) [Field K] [Finite K] {V : Type*} [Fintype V]
    {F : SimpleGraph V} (e : F ↪g HMY.polG K) {u v : V} (ne : u ≠ v) (miss : ¬ F.Adj u v) :
    Nat.card K ≤ (Unit11.paths F u v).card +
      (Nat.card K ^ 2 + Nat.card K + 1 - Fintype.card V) + 1 :=
  Unit11.Polarity.induced_polar_bound K e ne miss

end PackingReview
